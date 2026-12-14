from collections.abc import Iterable
from dataclasses import dataclass, replace
from typing import Self

from bits import Bits
from cells.draw import CellInstance
from cells.specs import PortName
from design.wires import WireId


@dataclass(frozen=True)
class WireRef:
    wire: WireId


@dataclass(frozen=True)
class NewUndriven:
    width: int


type Operand = Bits | WireRef | NewUndriven


@dataclass(frozen=True)
class NewDriven:
    width: int


type Sink = WireId | NewDriven


def existing_wires(sinks: Iterable[Sink]) -> list[WireId]:
    return [sink for sink in sinks if not isinstance(sink, NewDriven)]


# Matches kernel/celledges.cc, which check -assert uses: flip-flops register D and their clock, but async reset, set
# and load reach Q, and latches pass D through
def comb_input_ports(cell: CellInstance) -> set[PortName]:
    inputs = set(cell.input_widths())
    is_ff = cell.spec.group in ("reg", "reg_ff") or cell.spec.type == "$anyinit"
    if not is_ff or "latch" in cell.spec.type.lower():
        return inputs
    return inputs - {"D", "CLK", "C"}


type Key = str  # a port name for cells, a field name for slices and concats


class Item:
    def sinks(self) -> dict[Key, Sink]:
        raise NotImplementedError

    def operands(self) -> dict[Key, Operand]:
        raise NotImplementedError

    def comb_operands(self) -> set[Key]:
        # each of these reaches every sink through combinational logic
        return set(self.operands())

    def resolved(self, sinks: dict[Key, WireId], operands: dict[Key, Operand]) -> Self:
        raise NotImplementedError


@dataclass(frozen=True)
class CellItem(Item):
    cell: CellInstance
    inputs: dict[PortName, Operand]
    outputs: dict[PortName, Sink]

    def sinks(self) -> dict[Key, Sink]:
        return dict(self.outputs)

    def operands(self) -> dict[Key, Operand]:
        return dict(self.inputs)

    def comb_operands(self) -> set[Key]:
        return comb_input_ports(self.cell)

    def resolved(self, sinks: dict[Key, WireId], operands: dict[Key, Operand]) -> Self:
        return replace(self, inputs=operands, outputs=dict(sinks))


@dataclass(frozen=True)
class Slice(Item):
    target: Sink
    source: Operand  # a WireRef or NewUndriven, at least offset + length wide
    offset: int
    length: int

    def sinks(self) -> dict[Key, Sink]:
        return {"target": self.target}

    def operands(self) -> dict[Key, Operand]:
        return {"source": self.source}

    def resolved(self, sinks: dict[Key, WireId], operands: dict[Key, Operand]) -> Self:
        return replace(self, target=sinks["target"], source=operands["source"])


@dataclass(frozen=True)
class Concat(Item):
    target: Sink
    parts_lsb_first: tuple[Operand, ...]

    def sinks(self) -> dict[Key, Sink]:
        return {"target": self.target}

    def operands(self) -> dict[Key, Operand]:
        return {str(i): part for i, part in enumerate(self.parts_lsb_first)}

    def resolved(self, sinks: dict[Key, WireId], operands: dict[Key, Operand]) -> Self:
        return replace(self, target=sinks["target"], parts_lsb_first=tuple(operands.values()))


@dataclass(frozen=True)
class Process(Item):
    # TODO: switch rules over its targets. Add a DesignMachine rule for it once processes lower
    pass
