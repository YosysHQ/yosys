from collections.abc import Collection, Iterable, Sequence

from pyosys import libyosys as ys

from cells.draw import EnabledCells
from config import DesignConfig
from design.comb_graph import CombGraph
from design.items import CellItem, Concat, NewWire, Operand, Sink, Slice

TOP = "top"


# Items are drawn in full before they are added, so a draw that Hypothesis cuts short never leaves half a cell behind
class ModuleBuilder:
    def __init__(
        self, config: DesignConfig, cells: EnabledCells, input_widths: Sequence[int], output_widths: Sequence[int]
    ) -> None:
        self.config = config
        self.cells = cells
        self.design = ys.Design()
        self.module = self.design.addModule(f"\\{TOP}")
        self.graph = CombGraph()
        self.wires: list[ys.Wire] = []
        self.awaiting_driver: list[ys.Wire] = []

        for width in input_widths:
            self.new_wire(width).port_input = True
        for width in output_widths:
            self.new_undriven_wire(width).port_output = True

    def can_add_undriven(self, drawn: Collection[Operand] = ()) -> bool:
        drawn_new = sum(isinstance(operand, NewWire) for operand in drawn)
        return len(self.awaiting_driver) + drawn_new < self.config.max_undriven_wires

    def reachable_from(self, sinks: Iterable[Sink]) -> set[ys.Wire]:
        return self.graph.reachable_from(sink for sink in sinks if not isinstance(sink, NewWire))

    def add_cell(self, item: CellItem) -> None:
        sinks = {port: self.claim_sink(sink) for port, sink in item.outputs.items()}
        operands = {port: self.resolve_operand(operand) for port, operand in item.inputs.items()}

        cell_type = item.cell.spec.type
        cell = self.module.addCell(f"\\{cell_type.removeprefix('$')}_{self.module.cells_size()}", cell_type)
        for param, value in item.cell.param_consts().items():
            cell.setParam(f"\\{param}", value)
        for port, signal in (operands | sinks).items():
            cell.setPort(f"\\{port}", ys.SigSpec(signal))

        comb_operands = [operands[port] for port in item.cell.comb_input_ports()]
        for sink in sinks.values():
            self.add_comb_reads(comb_operands, sink)

    def add_slice(self, item: Slice) -> None:
        sink = self.claim_sink(item.target)
        source = self.resolve_operand(item.source)
        self.module.connect(ys.SigSpec(sink), ys.SigSpec(source).extract(item.offset, sink.width))
        self.add_comb_reads([source], sink)

    def add_concat(self, item: Concat) -> None:
        sink = self.claim_sink(item.target)
        parts = [self.resolve_operand(part) for part in item.parts_lsb_first]
        value = ys.SigSpec()
        for part in parts:
            value.append(ys.SigSpec(part))
        self.module.connect(ys.SigSpec(sink), value)
        self.add_comb_reads(parts, sink)

    def finish(self) -> ys.Design:
        for wire in self.awaiting_driver:
            tie_off = ys.Const.from_string(self.config.undriven_state * wire.width)
            self.module.connect(ys.SigSpec(wire), ys.SigSpec(tie_off))
        self.awaiting_driver.clear()
        self.module.fixup_ports()
        return self.design

    def new_wire(self, width: int) -> ys.Wire:
        wire = self.module.addWire(f"\\w{len(self.wires)}", width)
        self.wires.append(wire)
        return wire

    def new_undriven_wire(self, width: int) -> ys.Wire:
        wire = self.new_wire(width)
        self.awaiting_driver.append(wire)
        return wire

    def claim_sink(self, sink: Sink) -> ys.Wire:
        if isinstance(sink, NewWire):
            return self.new_wire(sink.width)
        self.awaiting_driver.remove(sink)
        return sink

    def resolve_operand(self, operand: Operand) -> ys.Const | ys.Wire:
        return self.new_undriven_wire(operand.width) if isinstance(operand, NewWire) else operand

    def add_comb_reads(self, operands: Iterable[ys.Const | ys.Wire], sink: ys.Wire) -> None:
        for operand in operands:
            if isinstance(operand, ys.Wire):
                self.graph.add_edge(operand, sink)
