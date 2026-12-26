from collections.abc import Set as AbstractSet
from dataclasses import dataclass

from pyosys import libyosys as ys

from cells.draw import CellInstance
from cells.specs import PortName


@dataclass(frozen=True)
class NewWire:
    width: int


type Operand = ys.Const | ys.Wire | NewWire
type Sink = ys.Wire | NewWire


@dataclass(frozen=True)
class OperandSlot:
    width: int
    blocked: AbstractSet[ys.Wire]


def operand_width(operand: Operand) -> int:
    return operand.size() if isinstance(operand, ys.Const) else operand.width


@dataclass(frozen=True)
class CellItem:
    cell: CellInstance
    inputs: dict[PortName, Operand]
    outputs: dict[PortName, Sink]


@dataclass(frozen=True)
class Slice:
    target: Sink
    source: Operand
    offset: int


@dataclass(frozen=True)
class Concat:
    target: Sink
    parts_lsb_first: tuple[Operand, ...]
