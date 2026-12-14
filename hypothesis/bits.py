from dataclasses import dataclass
from typing import Literal, Self

type State = Literal["0", "1", "x", "z"]


@dataclass(frozen=True)
class Bits:
    states_lsb_first: tuple[State, ...]

    @property
    def width(self) -> int:
        return len(self.states_lsb_first)

    @classmethod
    def from_int(cls, value: int, width: int) -> Self:
        return cls(tuple("1" if value >> i & 1 else "0" for i in range(width)))

    @classmethod
    def filled(cls, state: State, width: int) -> Self:
        return cls((state,) * width)
