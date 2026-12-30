from collections.abc import Iterable, Sequence
from itertools import product

from pyosys import libyosys as ys

from cells.specs import PortName
from config import DesignConfig
from design.attributes import Attributes
from design.comb_graph import CombGraph
from design.items import CellItem, Concat, NewWire, Operand, Sink, Slice
from design.settings import DesignSettings

TOP = "top"


def wires_in(signal: ys.SigSpec) -> set[ys.Wire]:
    return {bit.wire for bit in signal.bits() if bit.is_wire()}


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
        self.unannotated: list[ys.Wire | ys.Cell] = []

        for width in input_widths:
            self.new_wire(width).port_input = True
        for width in output_widths:
            self.new_undriven_wire(width).port_output = True

    def can_add_undriven(self, drawn: Iterable[Operand]) -> bool:
        drawn_new = sum(isinstance(operand, NewWire) for operand in drawn)
        return len(self.awaiting_driver) + drawn_new < self.config.max_undriven_wires

    def reachable_from(self, sinks: Iterable[Sink]) -> set[ys.Wire]:
        return self.graph.reachable_from(sink for sink in sinks if not isinstance(sink, NewWire))

    def add_cell(self, item: CellItem) -> dict[PortName, ys.Wire]:
        sinks = {port: self.claim_sink(sink) for port, sink in item.outputs.items()}
        inputs = {port: self.resolve_concat(concat) for port, concat in item.inputs.items()}

        cell_type = item.cell.spec.type
        cell = self.module.addCell(f"\\{cell_type.removeprefix('$')}_{self.module.cells_size()}", cell_type)
        self.unannotated.append(cell)
        for param, value in item.cell.param_consts().items():
            cell.setParam(f"\\{param}", value)
        for port, sink in sinks.items():
            cell.setPort(f"\\{port}", ys.SigSpec(sink))
        for port, signal in inputs.items():
            cell.setPort(f"\\{port}", signal)
            self.read |= wires_in(signal)

        for port, sink in product(item.cell.comb_input_ports(), sinks.values()):
            self.add_comb_reads(inputs[port], sink)
        return sinks

    def annotate(self, attributes: Sequence[Attributes]) -> None:
        for thing, values in zip(self.unannotated, attributes, strict=True):
            thing.attributes = values
        self.unannotated.clear()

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
        self.connect(wire, ys.SigSpec(tie_off))

    def unread_wires(self) -> list[ys.Wire]:
        return [wire for wire in self.wires if wire not in self.read and not wire.port_input]

    def new_wire(self, width: int) -> ys.Wire:
        wire = self.module.addWire(f"\\w{len(self.wires)}", width)
        self.wires.append(wire)
        self.unannotated.append(wire)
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

    def resolve_concat(self, concat: Concat) -> ys.SigSpec:
        signal = ys.SigSpec()
        for operand in concat:
            signal.append(self.resolve_operand(operand))
        if not self.settings.concats_as_wires:
            return signal
        wire = self.new_wire(signal.size())
        self.connect(wire, signal)
        return ys.SigSpec(wire)

    def resolve_operand(self, operand: Operand) -> ys.SigSpec:
        match operand:
            case NewWire(width):
                return ys.SigSpec(self.new_undriven_wire(width))
            case Slice(wire, offset, width):
                return ys.SigSpec(wire, offset, width)
            case ys.Const():
                return ys.SigSpec(operand)

    def connect(self, sink: ys.Wire, signal: ys.SigSpec) -> None:
        self.module.connect(ys.SigSpec(sink), signal)
        self.read |= wires_in(signal)
        self.add_comb_reads(signal, sink)

    def add_comb_reads(self, signal: ys.SigSpec, sink: ys.Wire) -> None:
        for wire in wires_in(signal):
            self.graph.add_edge(wire, sink)
