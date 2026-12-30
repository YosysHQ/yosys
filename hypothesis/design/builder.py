from collections.abc import Collection, Iterable, Sequence

from pyosys import libyosys as ys

from config import DesignConfig
from design.comb_graph import CombGraph
from design.items import CellItem, Concat, NewWire, Operand, Sink, Slice
from design.settings import DesignSettings

TOP = "top"


# Items are drawn in full before they are added, so a draw that Hypothesis cuts short never leaves half a cell behind
class ModuleBuilder:
    def __init__(
        self,
        config: DesignConfig,
        settings: DesignSettings,
        input_widths: Sequence[int],
        output_widths: Sequence[int],
    ) -> None:
        self.config = config
        self.settings = settings
        self.design = ys.Design()
        self.module = self.design.addModule(f"\\{TOP}")
        self.graph = CombGraph()
        self.wires: list[ys.Wire] = []
        self.awaiting_driver: list[ys.Wire] = []
        self.read: set[ys.Wire] = set()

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
            self.close_undriven(wire)
        self.awaiting_driver.clear()
        if self.settings.unread_as_outputs:
            for wire in self.unread_wires():
                wire.port_output = True
        self.module.fixup_ports()
        return self.design

    def close_undriven(self, wire: ys.Wire) -> None:
        if self.settings.undriven_as_inputs and not wire.port_output:
            wire.port_input = True
            return
        tie_off = ys.Const.from_string(self.settings.undriven_state * wire.width)
        self.module.connect(ys.SigSpec(wire), ys.SigSpec(tie_off))

    def unread_wires(self) -> list[ys.Wire]:
        return [wire for wire in self.wires if wire not in self.read and not wire.port_input]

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
        resolved = self.new_undriven_wire(operand.width) if isinstance(operand, NewWire) else operand
        if isinstance(resolved, ys.Wire):
            self.read.add(resolved)
        return resolved

    def add_comb_reads(self, operands: Iterable[ys.Const | ys.Wire], sink: ys.Wire) -> None:
        for operand in operands:
            if isinstance(operand, ys.Wire):
                self.graph.add_edge(operand, sink)
