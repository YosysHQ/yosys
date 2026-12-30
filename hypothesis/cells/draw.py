from dataclasses import dataclass
from functools import cache
from itertools import groupby

from hypothesis import strategies as st
from pyosys import libyosys as ys

from cells.constraints import UNSUPPORTED_GROUPS, UNSUPPORTED_TYPES, constraints_for
from cells.specs import (
    INT_PARAM_WIDTH,
    CellGroup,
    CellSpec,
    CellType,
    IntParams,
    ParamName,
    PortDirection,
    PortName,
    load_cell_specs,
)
from config import DesignConfig, IntRange

type EnabledCells = dict[CellGroup, tuple[CellType, ...]]

NOTHING_FIXED: IntParams = {}
REGISTERED_PORTS = frozenset({"D", "CLK", "C"})


@dataclass(frozen=True)
class CellInstance:
    spec: CellSpec
    int_params: dict[ParamName, int]
    bits_params: dict[ParamName, ys.Const]

    def param_consts(self) -> dict[ParamName, ys.Const]:
        return {name: ys.Const(value, INT_PARAM_WIDTH) for name, value in self.int_params.items()} | self.bits_params

    def port_widths(self, direction: PortDirection) -> dict[PortName, int]:
        return self.spec.port_widths(self.int_params, direction)

    def comb_input_ports(self) -> set[PortName]:
        inputs = set(self.port_widths("input"))
        return inputs - REGISTERED_PORTS if self.spec.is_flip_flop else inputs


def fits_width_range(spec: CellSpec, int_params: IntParams, widths: IntRange) -> bool:
    used_widths = [
        *spec.port_widths(int_params, "input").values(),
        *spec.port_widths(int_params, "output").values(),
        *(constraint.width(int_params) for constraint in constraints_for(spec).bits.values()),
    ]
    return max(used_widths, default=0) <= widths.max


# Narrow width ranges, e.g. 1..1, leave some cells like $concat with no valid params at all
def smallest_form(spec: CellSpec, widths: IntRange, fixed: IntParams = NOTHING_FIXED) -> IntParams | None:
    smallest: dict[ParamName, int] = {}
    for name, constraint in constraints_for(spec).ints.items():
        value_range = constraint.value_range(smallest, widths)
        if value_range is None or fixed.get(name, value_range.min) not in value_range:
            return None
        smallest[name] = fixed.get(name, value_range.min)
    return smallest if fits_width_range(spec, smallest, widths) else None


def is_drawable(spec: CellSpec, widths: IntRange) -> bool:
    supported = spec.group not in UNSUPPORTED_GROUPS and spec.type not in UNSUPPORTED_TYPES
    return supported and smallest_form(spec, widths) is not None


# Sorted so draws replay the same way across processes
@cache
def drawable_cells(widths: IntRange) -> EnabledCells:
    drawable = sorted(
        (spec for spec in load_cell_specs().values() if is_drawable(spec, widths)),
        key=lambda spec: (spec.group, spec.type),
    )
    return {
        group: tuple(spec.type for spec in specs) for group, specs in groupby(drawable, key=lambda spec: spec.group)
    }


def allowed_cells(config: DesignConfig) -> EnabledCells:
    specs = load_cell_specs()
    by_group = {
        group: tuple(cell_type for cell_type in cell_types if config.cells(specs[cell_type]))
        for group, cell_types in drawable_cells(config.width_range).items()
    }
    allowed = {group: cell_types for group, cell_types in by_group.items() if cell_types}
    assert allowed, "DesignConfig.cells allows no cell that fits width_range"
    return allowed


# Swarm testing: each test case enables a subset of groups, and a subset of types within each
@st.composite
def swarm_enabled_cells(draw, config: DesignConfig) -> EnabledCells:
    drawable = allowed_cells(config)
    groups = draw(st.lists(st.sampled_from(tuple(drawable)), min_size=1, unique=True))
    return {
        group: tuple(sorted(draw(st.lists(st.sampled_from(drawable[group]), min_size=1, unique=True))))
        for group in sorted(groups)
    }


@st.composite
def cell_instance(draw, spec: CellSpec, config: DesignConfig, fixed: IntParams = NOTHING_FIXED) -> CellInstance:
    constraints = constraints_for(spec)
    ints: dict[ParamName, int] = {}
    for name, constraint in constraints.ints.items():
        ints[name] = fixed[name] if name in fixed else draw(constraint.values(ints, config.width_range))
    assert fits_width_range(spec, ints, config.width_range), f"{spec.type}: bounds too loose for {ints}"

    bits = {name: draw(constraint.values(ints)) for name, constraint in constraints.bits.items()}
    return CellInstance(spec, ints, bits)


def params_to_read(spec: CellSpec, width: int) -> IntParams:
    return {name: width for name in ("A_WIDTH", "WIDTH") if name in spec.params}


@cache
def can_fold(spec: CellSpec, width: int, widths: IntRange) -> bool:
    smallest = smallest_form(spec, widths, fixed=params_to_read(spec, width))
    if smallest is None:
        return False
    return spec.port_widths(smallest, "input").get("A") == width and "Y" in spec.port_widths(smallest, "output")


def foldable_cells(enabled: EnabledCells, width: int, widths: IntRange) -> list[CellSpec]:
    specs = (load_cell_specs()[cell_type] for cell_types in enabled.values() for cell_type in cell_types)
    return [spec for spec in specs if can_fold(spec, width, widths)]


# Group first, then type, so the many gate-level types don't dominate
@st.composite
def cells(draw, enabled: EnabledCells, config: DesignConfig) -> CellInstance:
    group = draw(st.sampled_from(tuple(enabled)))
    cell_type = draw(st.sampled_from(enabled[group]))
    return draw(cell_instance(load_cell_specs()[cell_type], config))
