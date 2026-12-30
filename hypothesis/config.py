from collections.abc import Callable
from dataclasses import dataclass
from typing import Literal

from hypothesis import strategies as st
from hypothesis.strategies import SearchStrategy
from pyosys import libyosys as ys

from cells.specs import CellSpec
from design.attributes import ATTRIBUTE_VALUES, AttributeName

type State = Literal["0", "1", "x", "z"]


@dataclass(frozen=True)
class IntRange:
    min: int
    max: int

    def __post_init__(self) -> None:
        assert 0 <= self.min <= self.max, f"range {self.min}..{self.max} is empty or negative"

    def __contains__(self, value: int) -> bool:
        return self.min <= value <= self.max

    def values(self) -> SearchStrategy[int]:
        return st.integers(self.min, self.max)


def any_cell(spec: CellSpec) -> bool:
    return True


# What a test allows. DesignSettings holds what one design drew from it.
@dataclass(frozen=True)
class DesignConfig:
    width_range: IntRange = IntRange(1, 32)  # wires, cell ports and wide cell params such as LUT
    input_range: IntRange = IntRange(0, 3)
    output_range: IntRange = IntRange(1, 3)
    concat_part_range: IntRange = IntRange(1, 3)  # every cell input is a concat
    fold_length_range: IntRange = IntRange(2, 5)
    max_undriven_wires: int = 4
    max_items: int = 30
    const_states: frozenset[State] = frozenset({"0", "1"})  # constant operands only, cell params stay 0/1

    cells: Callable[[CellSpec], bool] = any_cell
    attributes: frozenset[AttributeName] = frozenset(ATTRIBUTE_VALUES)

    undriven_state: SearchStrategy[State] = st.just("0")
    undriven_as_inputs: SearchStrategy[bool] = st.booleans()
    unread_as_outputs: SearchStrategy[bool] = st.booleans()
    concats_as_wires: SearchStrategy[bool] = st.booleans()
    prefer_whole_wires: SearchStrategy[bool] = st.booleans()
    select_part: SearchStrategy[bool] = st.booleans()

    def __post_init__(self) -> None:
        assert self.width_range.min >= 1, "wires need at least 1 bit"
        assert self.concat_part_range.min >= 1, "a concat needs at least one part"
        assert self.const_states, "constants need at least one state"

    def enabled_attributes(self) -> SearchStrategy[list[AttributeName]]:
        return st.lists(st.sampled_from(sorted(self.attributes)), unique=True) if self.attributes else st.just([])

    def input_widths(self) -> SearchStrategy[list[int]]:
        return st.lists(self.width_range.values(), min_size=self.input_range.min, max_size=self.input_range.max)

    def output_widths(self) -> SearchStrategy[list[int]]:
        return st.lists(self.width_range.values(), min_size=self.output_range.min, max_size=self.output_range.max)

    def consts(self, width: int) -> SearchStrategy[ys.Const]:
        states = sorted(self.const_states)
        states_lsb_first = st.lists(st.sampled_from(states), min_size=width, max_size=width)
        return states_lsb_first.map(lambda bits: ys.Const.from_string("".join(reversed(bits))))


DEFAULT_CONFIG = DesignConfig()
