# Param constraints that cells.json lacks. Source: InternalCellChecker::check() in kernel/rtlil.cc

import re
from collections.abc import Mapping
from dataclasses import dataclass
from functools import cache
from typing import ClassVar

from cells.specs import CellSpec, CellType, Expr, ParamName
from config import DesignConfig, IntRange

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

PARAM_NAME = re.compile(r"\b[A-Z_][A-Z0-9_]*\b")


# MIN and MAX are the design's width range for signals
def evaluate(expr: Expr, params: Mapping[ParamName, int], config: DesignConfig) -> int:
    return eval(expr, {}, {**params, "MIN": config.width_range.min, "MAX": config.width_range.max})


class Constraint:
    draw_order: ClassVar[int]


class IntConstraint(Constraint):
    # None when no value is valid, e.g. a cell too wide for the width range
    def value_range(self, params: Mapping[ParamName, int], config: DesignConfig) -> IntRange | None:
        raise NotImplementedError


@dataclass(frozen=True)
class AnyWidth(IntConstraint):
    draw_order = 0

    def value_range(self, params: Mapping[ParamName, int], config: DesignConfig) -> IntRange | None:
        return config.width_range


@dataclass(frozen=True)
class Between(IntConstraint):
    draw_order = 1
    lo: Expr
    hi: Expr

    def value_range(self, params: Mapping[ParamName, int], config: DesignConfig) -> IntRange | None:
        lo, hi = evaluate(self.lo, params, config), evaluate(self.hi, params, config)
        return IntRange(lo, hi) if 0 <= lo <= hi else None


@dataclass(frozen=True)
class Flag(IntConstraint):
    draw_order = 2

    def value_range(self, params: Mapping[ParamName, int], config: DesignConfig) -> IntRange | None:
        return IntRange(0, 1)


@dataclass(frozen=True)
class Fixed(IntConstraint):
    draw_order = 3
    value: int

    def value_range(self, params: Mapping[ParamName, int], config: DesignConfig) -> IntRange | None:
        return IntRange(self.value, self.value)


@dataclass(frozen=True)
class SameAs(IntConstraint):
    draw_order = 4
    param: ParamName

    def value_range(self, params: Mapping[ParamName, int], config: DesignConfig) -> IntRange | None:
        return IntRange(params[self.param], params[self.param])


@dataclass(frozen=True)
class BitsParam(Constraint):
    draw_order = 5
    width: Expr

    def bit_width(self, params: Mapping[ParamName, int], config: DesignConfig) -> int:
        return evaluate(self.width, params, config)


type Constraints = dict[ParamName, Constraint]


def int_constraints(constraints: Constraints) -> dict[ParamName, IntConstraint]:
    return {name: constraint for name, constraint in constraints.items() if isinstance(constraint, IntConstraint)}


def bits_param_widths(constraints: Constraints, params: Mapping[ParamName, int], config: DesignConfig) -> list[int]:
    return [c.bit_width(params, config) for c in constraints.values() if isinstance(c, BitsParam)]


def default_cell_constraints(spec: CellSpec) -> Constraints:
    bool_cons: Constraints = {p: Flag() for p in spec.params if p.endswith(("_SIGNED", "_POLARITY"))}
    val_cons: Constraints = {p: BitsParam("WIDTH") for p in spec.params if p.endswith("_VALUE")}
    return bool_cons | val_cons


# Bounds leave room for the params drawn after them at their minimum, so a range is never empty once the cell's
# smallest form fits. They may be tighter than needed, never looser. max(x, 1) guards against MIN = 0.
def cell_specific_constraints(spec: CellSpec) -> Constraints:
    match spec.type:
        case cell_type if cell_type in SAME_SIGN_CELLS:
            return {"B_SIGNED": SameAs("A_SIGNED")}
        case "$shl" | "$shr" | "$sshl" | "$sshr":
            return {"B_SIGNED": Fixed(0)}
        case "$shiftx":
            return {"A_SIGNED": Fixed(0)}
        case "$slice":
            return {
                "Y_WIDTH": Between("MIN", "A_WIDTH"),
                "OFFSET": Between("0", "A_WIDTH - Y_WIDTH"),
            }
        case "$concat":  # Y = A_WIDTH + B_WIDTH
            return {
                "A_WIDTH": Between("MIN", "MAX - MIN"),
                "B_WIDTH": Between("MIN", "MAX - A_WIDTH"),
            }
        case "$pmux":  # B = WIDTH * S_WIDTH
            return {
                "S_WIDTH": Between("MIN", "MAX // max(MIN, 1)"),
                "WIDTH": Between("MIN", "MAX // max(S_WIDTH, 1)"),
            }
        case "$bmux" | "$demux":  # A or Y = WIDTH << S_WIDTH
            return {
                "S_WIDTH": Between("MIN", "(MAX // max(MIN, 1)).bit_length() - 1"),
                "WIDTH": Between("MIN", "MAX >> S_WIDTH"),
            }
        case "$lut":  # LUT = 1 << WIDTH
            return {
                "WIDTH": Between("MIN", "MAX.bit_length() - 1"),
                "LUT": BitsParam("1 << WIDTH"),
            }
        case "$sop":  # TABLE = 2 * WIDTH * DEPTH
            return {
                "WIDTH": Between("MIN", "MAX // max(2 * MIN, 1)"),
                "DEPTH": Between("MIN", "MAX // max(2 * WIDTH, 1)"),
                "TABLE": BitsParam("2 * WIDTH * DEPTH"),
            }
        case _:
            return {}


def unconstrained_width_params(spec: CellSpec, constraints: Constraints) -> Constraints:
    width_exprs = [port.width for port in spec.ports] + [
        c.width for c in constraints.values() if isinstance(c, BitsParam)
    ]
    names = dict.fromkeys(PARAM_NAME.findall(" ".join(width_exprs)))  # a dict dedupes and keeps first-seen order
    return {name: AnyWidth() for name in names if name not in constraints}


@cache
def constraints_for(spec: CellSpec) -> Constraints:
    constraints = default_cell_constraints(spec) | cell_specific_constraints(spec)
    constraints |= unconstrained_width_params(spec, constraints)
    # a param with no constraint means simlib grew something this file doesn't know about
    missing = set(spec.params) - constraints.keys()
    assert not missing, f"{spec.type}: params without a constraint: {missing}"
    return dict(sorted(constraints.items(), key=lambda item: item[1].draw_order))
