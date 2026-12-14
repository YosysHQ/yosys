from dataclasses import dataclass
from typing import Literal

from hypothesis import strategies as st
from hypothesis.strategies import SearchStrategy

from bits import Bits, State


@dataclass(frozen=True)
class IntRange:
    min: int  # inclusive
    max: int  # inclusive

    def __post_init__(self) -> None:
        assert 0 <= self.min <= self.max, f"range {self.min}..{self.max} is empty or negative"

    def values(self) -> SearchStrategy[int]:
        return st.integers(self.min, self.max)


# What teardown does with wires that are read, or are output ports, but that no item drives.
#
# TODO: a "leave" policy, keeping them undriven for tests like setundef. prepare would have to check without -assert.
#
# TODO: a "slice" policy, driving each one from a slice of an existing signal. That's closer to a real design than a
# constant, and gives passes more to work with. Two problems:
#   - teardown can't draw, so the source has to be drawn when the wire is created, in the same rule
#     (ModuleBuilder.resolve_operand)
#   - a source picked then may later come to depend on this wire. Teardown has to re-check with WireGraph.reaches,
#     and fall back to a constant if the slice would close a comb loop
type UndrivenPolicy = Literal["zero", "x"]


@dataclass(frozen=True)
class DesignConfig:
    width_range: IntRange = IntRange(1, 32)  # wires, cell ports and cell bits params
    input_range: IntRange = IntRange(0, 3)
    output_range: IntRange = IntRange(1, 3)
    concat_part_range: IntRange = IntRange(2, 3)
    max_undriven_wires: int = 4
    max_items: int = 30
    const_states: frozenset[State] = frozenset({"0", "1"})  # bits of constant operands. Params stay 0/1
    undriven: UndrivenPolicy = "zero"

    def __post_init__(self) -> None:
        assert self.width_range.max >= 1, "wires need at least 1 bit"
        assert self.concat_part_range.min >= 1, "a concat needs at least one part"
        assert self.const_states, "constants need at least one state"

    def wire_widths(self, at_least: int = 1) -> SearchStrategy[int]:
        # cell width params may be 0, wires may not
        low = max(at_least, self.width_range.min, 1)
        return st.integers(low, max(low, self.width_range.max))

    def input_widths(self) -> SearchStrategy[list[int]]:
        return st.lists(self.wire_widths(), min_size=self.input_range.min, max_size=self.input_range.max)

    def output_widths(self) -> SearchStrategy[list[int]]:
        return st.lists(self.wire_widths(), min_size=self.output_range.min, max_size=self.output_range.max)

    def const_bits(self, width: int) -> SearchStrategy[Bits]:
        states = sorted(self.const_states)  # "0" first, so constants shrink to 0
        per_bit = st.lists(st.sampled_from(states), min_size=width, max_size=width)
        return per_bit.map(lambda bits: Bits(tuple(bits)))


DEFAULT_CONFIG = DesignConfig()
