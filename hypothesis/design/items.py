from collections.abc import Set as AbstractSet
from dataclasses import dataclass

from pyosys import libyosys as ys

from cells.draw import CellInstance
from cells.specs import PortName


@dataclass(frozen=True)
class NewWire:
    width: int


@dataclass(frozen=True)
class Slice:
    wire: ys.Wire
    offset: int
    width: int


type Operand = ys.Const | NewWire | Slice
type Concat = list[Operand]  # lsb first
type Sink = ys.Wire | NewWire


@dataclass(frozen=True)
class OperandSlot:
    width: int
    blocked: AbstractSet[ys.Wire]


@dataclass(frozen=True)
class CellItem:
    cell: CellInstance
    inputs: dict[PortName, Concat]
    outputs: dict[PortName, Sink]
