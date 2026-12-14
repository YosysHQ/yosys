from collections.abc import Sequence
from dataclasses import dataclass, field, replace
from typing import Self

from bits import Bits, State
from cells.draw import EnabledCells
from config import DesignConfig, UndrivenPolicy
from design.items import Concat, Item, NewDriven, NewUndriven, Operand, Sink, WireRef
from design.wires import WireGraph, WireId

TIE_OFF_STATES: dict[UndrivenPolicy, State] = {"zero": "0", "x": "x"}


# Hypothesis draws the items. The graph and the undriven list are derived from them, and add() is the only writer.
@dataclass
class ModuleBuilder:
    config: DesignConfig
    cells: EnabledCells
    graph: WireGraph
    undriven: list[WireId]  # read, or an output port, with no driver yet
    items: list[Item] = field(default_factory=list)  # resolved, in the order they were added

    @classmethod
    def with_ports(
        cls, config: DesignConfig, cells: EnabledCells, input_widths: Sequence[int], output_widths: Sequence[int]
    ) -> Self:
        graph = WireGraph()
        for width in input_widths:
            graph.add(width, "input")
        outputs = [graph.add(width, "output") for width in output_widths]
        return cls(config, cells, graph, outputs)

    def sink_width(self, sink: Sink) -> int:
        return sink.width if isinstance(sink, NewDriven) else self.graph.wires[sink].width

    def add(self, item: Item) -> None:
        sinks = {key: self.claim_sink(sink) for key, sink in item.sinks().items()}
        operands = {key: self.resolve_operand(operand) for key, operand in item.operands().items()}
        for key in item.comb_operands():
            for sink in sinks.values():
                self.add_comb_read(operands[key], sink)
        self.items.append(item.resolved(sinks, operands))

    def claim_sink(self, sink: Sink) -> WireId:
        if isinstance(sink, NewDriven):
            return self.graph.add(sink.width)
        self.undriven.remove(sink)
        return sink

    def resolve_operand(self, operand: Operand) -> Operand:
        if not isinstance(operand, NewUndriven):
            return operand
        wire = self.graph.add(operand.width)
        self.undriven.append(wire)
        return WireRef(wire)

    def add_comb_read(self, operand: Operand, sink: WireId) -> None:
        if isinstance(operand, WireRef):
            self.graph.add_comb_edge(operand.wire, sink)

    def with_undriven_tied_off(self) -> ModuleBuilder:
        state = TIE_OFF_STATES[self.config.undriven]
        ties = [Concat(wire, (Bits.filled(state, self.sink_width(wire)),)) for wire in self.undriven]
        return replace(self, items=[*self.items, *ties], undriven=[])
