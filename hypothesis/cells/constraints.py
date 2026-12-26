# Param constraints that simlib lacks. Source: InternalCellChecker::check() in kernel/rtlil.cc

from collections.abc import Callable
from dataclasses import dataclass
from functools import cache

from hypothesis import strategies as st
from hypothesis.strategies import SearchStrategy
from pyosys import libyosys as ys

from cells.specs import CellSpec, CellType, IntParams, ParamName
from config import IntRange

UNSUPPORTED_GROUPS = frozenset({"mem", "fsm", "spec", "debug", "formal_tag"})
UNSUPPORTED_TYPES = frozenset({"$macc", "$macc_v2", "$input_port", "$connect"})

# InternalCellChecker calls check_expected(true) for these, which requires A_SIGNED == B_SIGNED
SAME_SIGN_CELLS: frozenset[CellType] = frozenset(
    {
        "$and",
        "$or",
        "$xor",
        "$xnor",
        "$lt",
        "$le",
        "$eq",
        "$ne",
        "$eqx",
        "$nex",
        "$ge",
        "$gt",
        "$add",
        "$sub",
        "$mul",
        "$div",
        "$mod",
        "$divfloor",
        "$modfloor",
        "$alu",
    }
)

type Bound = Callable[[IntParams, IntRange], int]


# Every method takes the params drawn so far, and the design's width range
class IntConstraint:
    # None when no value is valid, e.g. a cell too wide for the width range
    def value_range(self, params: IntParams, widths: IntRange) -> IntRange | None:
        raise NotImplementedError

    def values(self, params: IntParams, widths: IntRange) -> SearchStrategy[int]:
        value_range = self.value_range(params, widths)
        assert value_range is not None, f"{self} has no value for {params}"
        return value_range.values()


@dataclass(frozen=True)
class AnyWidth(IntConstraint):
    def value_range(self, params: IntParams, widths: IntRange) -> IntRange | None:
        return widths


@dataclass(frozen=True)
class UpTo(IntConstraint):
    largest: Bound
    smallest: Bound = lambda params, widths: widths.min

    def value_range(self, params: IntParams, widths: IntRange) -> IntRange | None:
        smallest, largest = self.smallest(params, widths), self.largest(params, widths)
        return IntRange(smallest, largest) if smallest <= largest else None


@dataclass(frozen=True)
class Flag(IntConstraint):
    def value_range(self, params: IntParams, widths: IntRange) -> IntRange | None:
        return IntRange(0, 1)


@dataclass(frozen=True)
class Fixed(IntConstraint):
    value: int

    def value_range(self, params: IntParams, widths: IntRange) -> IntRange | None:
        return IntRange(self.value, self.value)


@dataclass(frozen=True)
class SameAs(IntConstraint):
    param: ParamName

    def value_range(self, params: IntParams, widths: IntRange) -> IntRange | None:
        return IntRange(params[self.param], params[self.param])


@dataclass(frozen=True)
class BitsConstraint:
    width: Callable[[IntParams], int]

    def values(self, params: IntParams) -> SearchStrategy[ys.Const]:
        width = self.width(params)
        return st.integers(0, 2**width - 1).map(lambda value: ys.Const.from_string(f"{value:0{width}b}"))


# Ints are drawn in order, and may depend on the ones before them. Bits come last, since their widths depend on ints.
@dataclass(frozen=True)
class CellConstraints:
    ints: dict[ParamName, IntConstraint]
    bits: dict[ParamName, BitsConstraint]


def pmux_widths() -> dict[ParamName, IntConstraint]:
    return {
        "S_WIDTH": UpTo(lambda params, widths: widths.max // widths.min),
        "WIDTH": UpTo(lambda params, widths: widths.max // params["S_WIDTH"]),
    }


def bmux_widths() -> dict[ParamName, IntConstraint]:
    return {
        "S_WIDTH": UpTo(lambda params, widths: floor_log2(widths.max // widths.min)),
        "WIDTH": UpTo(lambda params, widths: widths.max >> params["S_WIDTH"]),
    }


def lut_widths() -> dict[ParamName, IntConstraint]:
    return {"WIDTH": UpTo(lambda params, widths: floor_log2(widths.max))}


def sop_widths() -> dict[ParamName, IntConstraint]:
    return {
        "WIDTH": UpTo(lambda params, widths: widths.max // (2 * widths.min)),
        "DEPTH": UpTo(lambda params, widths: widths.max // (2 * params["WIDTH"])),
    }


def concat_widths() -> dict[ParamName, IntConstraint]:
    return {
        "A_WIDTH": UpTo(lambda params, widths: widths.max - widths.min),
        "B_WIDTH": UpTo(lambda params, widths: widths.max - params["A_WIDTH"]),
    }


def slice_bounds() -> dict[ParamName, IntConstraint]:
    return {
        "Y_WIDTH": UpTo(lambda params, widths: params["A_WIDTH"]),
        "OFFSET": UpTo(lambda params, widths: params["A_WIDTH"] - params["Y_WIDTH"], smallest=lambda params, widths: 0),
    }


def floor_log2(value: int) -> int:
    return value.bit_length() - 1


# Bounds leave room for the params drawn after them at their minimum, so a range is never empty once the cell's
# smallest form fits. They may be tighter than needed, never looser.
def cell_specific_ints(cell_type: CellType) -> dict[ParamName, IntConstraint]:
    match cell_type:
        case "$shl" | "$shr" | "$sshl" | "$sshr":
            return {"B_SIGNED": Fixed(0)}
        case "$shiftx":
            return {"A_SIGNED": Fixed(0)}
        case "$slice":
            return slice_bounds()
        case "$concat":
            return concat_widths()
        case "$pmux":
            return pmux_widths()
        case "$bmux" | "$demux":
            return bmux_widths()
        case "$lut":
            return lut_widths()
        case "$sop":
            return sop_widths()
        case _ if cell_type in SAME_SIGN_CELLS:
            return {"B_SIGNED": SameAs("A_SIGNED")}
        case _:
            return {}


def default_ints(spec: CellSpec) -> dict[ParamName, IntConstraint]:
    widths: dict[ParamName, IntConstraint] = {name: AnyWidth() for name in spec.params if name.endswith("WIDTH")}
    flags: dict[ParamName, IntConstraint] = {
        name: Flag() for name in spec.params if name.endswith(("_SIGNED", "_POLARITY"))
    }
    return widths | flags


def bits_constraints(spec: CellSpec) -> dict[ParamName, BitsConstraint]:
    match spec.type:
        case "$lut":
            return {"LUT": BitsConstraint(lambda params: 1 << params["WIDTH"])}
        case "$sop":
            return {"TABLE": BitsConstraint(lambda params: 2 * params["WIDTH"] * params["DEPTH"])}
        case _:
            return {
                name: BitsConstraint(lambda params: params["WIDTH"]) for name in spec.params if name.endswith("_VALUE")
            }


@cache
def constraints_for(spec: CellSpec) -> CellConstraints:
    specific = cell_specific_ints(spec.type)
    defaults = {name: default for name, default in default_ints(spec).items() if name not in specific}
    constraints = CellConstraints(defaults | specific, bits_constraints(spec))

    unknown = set(spec.params) - constraints.ints.keys() - constraints.bits.keys()
    assert not unknown, f"simlib gained params this file doesn't constrain: {spec.type} {unknown}"
    return constraints
