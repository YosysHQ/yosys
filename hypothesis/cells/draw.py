from collections.abc import Mapping
from dataclasses import dataclass
from functools import cache
from itertools import groupby

from hypothesis import strategies as st

from bits import Bits
from cells.constraints import (
    UNSUPPORTED_GROUPS,
    UNSUPPORTED_TYPES,
    BitsParam,
    Constraint,
    Constraints,
    IntConstraint,
    bits_param_widths,
    constraints_for,
    int_constraints,
)
from cells.specs import CellGroup, CellSpec, CellType, ParamName, PortDirection, PortName, load_cell_specs
from config import DesignConfig

type ParamValues = dict[ParamName, int | Bits]


@dataclass(frozen=True)
class EnabledCells:
    types_by_group: dict[CellGroup, tuple[CellType, ...]]


@dataclass(frozen=True)
class CellInstance:
    spec: CellSpec
    params: ParamValues

    def int_params(self) -> dict[ParamName, int]:
        return {name: value for name, value in self.params.items() if isinstance(value, int)}

    def port_widths(self, direction: PortDirection) -> dict[PortName, int]:
        widths = self.spec.port_widths(self.int_params())
        return {port.name: widths[port.name] for port in self.spec.ports if port.direction == direction}

    def input_widths(self) -> dict[PortName, int]:
        return self.port_widths("input")

    def output_widths(self) -> dict[PortName, int]:
        return self.port_widths("output")


def fits_width_range(
    spec: CellSpec, constraints: Constraints, params: Mapping[ParamName, int], config: DesignConfig
) -> bool:
    widths = [*spec.port_widths(params).values(), *bits_param_widths(constraints, params, config)]
    return max(widths, default=0) <= config.width_range.max


# Every supported cell fits a sensible width range. Narrow ones (e.g. 1..1) leave some cells, like $concat, with no
# valid params at all.
def smallest_form_fits(spec: CellSpec, config: DesignConfig) -> bool:
    constraints = constraints_for(spec)
    params: dict[ParamName, int] = {}
    for name, constraint in int_constraints(constraints).items():
        values = constraint.value_range(params, config)
        if values is None:
            return False
        params[name] = values.min
    return fits_width_range(spec, constraints, params, config)


def is_drawable(spec: CellSpec, config: DesignConfig) -> bool:
    supported = spec.group not in UNSUPPORTED_GROUPS and spec.type not in UNSUPPORTED_TYPES
    return supported and smallest_form_fits(spec, config)


# Sorted so draws replay the same way across processes
@cache
def drawable_types_by_group(config: DesignConfig) -> dict[CellGroup, tuple[CellType, ...]]:
    drawable = sorted(
        (spec for spec in load_cell_specs().values() if is_drawable(spec, config)),
        key=lambda spec: (spec.group, spec.type),
    )
    return {
        group: tuple(spec.type for spec in specs) for group, specs in groupby(drawable, key=lambda spec: spec.group)
    }


# Swarm testing: each test case enables a subset of groups, and a subset of types within each
@st.composite
def swarm_enabled_cells(draw, config: DesignConfig) -> EnabledCells:
    table = drawable_types_by_group(config)
    groups = draw(st.lists(st.sampled_from(tuple(table)), min_size=1, unique=True))

    types_by_group = {}
    for group in sorted(groups):
        cell_types = draw(st.lists(st.sampled_from(table[group]), min_size=1, unique=True))
        types_by_group[group] = tuple(sorted(cell_types))
    return EnabledCells(types_by_group)


@st.composite
def param_value(draw, constraint: Constraint, drawn_ints: Mapping[ParamName, int], config: DesignConfig) -> int | Bits:
    if isinstance(constraint, BitsParam):
        width = constraint.bit_width(drawn_ints, config)
        return Bits.from_int(draw(st.integers(0, 2**width - 1)), width)
    assert isinstance(constraint, IntConstraint), f"unknown constraint {constraint!r}"
    values = constraint.value_range(drawn_ints, config)
    assert values is not None, f"{constraint} has no value for {drawn_ints}"
    return draw(values.values())


@st.composite
def cell_params(draw, spec: CellSpec, config: DesignConfig) -> ParamValues:
    constraints = constraints_for(spec)
    ints: dict[ParamName, int] = {}
    bits: dict[ParamName, Bits] = {}
    for name, constraint in constraints.items():
        value = draw(param_value(constraint, ints, config))
        if isinstance(value, Bits):
            bits[name] = value
        else:
            ints[name] = value

    # guards the hand-written bounds in cell_specific_constraints
    assert fits_width_range(spec, constraints, ints, config), f"{spec.type}: bounds too loose for {ints}"
    return ints | bits


# Group first, then type, so the many gate-level types don't dominate
@st.composite
def cells(draw, enabled: EnabledCells, config: DesignConfig) -> CellInstance:
    group = draw(st.sampled_from(tuple(enabled.types_by_group)))
    cell_type = draw(st.sampled_from(enabled.types_by_group[group]))
    spec = load_cell_specs()[cell_type]
    return CellInstance(spec, draw(cell_params(spec, config)))
