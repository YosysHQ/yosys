import json
from collections.abc import Mapping
from dataclasses import dataclass
from functools import cache
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import Literal

from pyosys import libyosys as ys

type CellType = str  # e.g. "$add"
type CellGroup = str  # e.g. "binary"
type ParamName = str
type PortName = str
type PortDirection = Literal["input", "output"]
type IntParams = Mapping[ParamName, int]

INT_PARAM_WIDTH = 32

# simlib and simcells hide their flip-flops behind the *_FF defines
READ_CELL_LIBRARY = (
    "read_verilog -lib -icells -formal -D SIMLIB_NOCHECKS -D SIMLIB_FF -D SIMCELLS_FF +/simlib.v +/simcells.v"
)


def unescaped(name: ys.IdString) -> str:
    return str(name).removeprefix("\\")


@cache
def cell_library() -> ys.Design:
    library = ys.Design()
    library.run_pass(f"tee -q {READ_CELL_LIBRARY}")
    return library


@dataclass(frozen=True)
class CellSpec:
    type: CellType
    group: CellGroup
    module: ys.Module

    @property
    def params(self) -> tuple[ParamName, ...]:
        return tuple(map(unescaped, self.module.avail_parameters))

    @property
    def is_flip_flop(self) -> bool:
        is_register = self.group in ("reg", "reg_ff") or self.type == "$anyinit"
        return is_register and "latch" not in self.type.lower()

    @property
    def is_foldable(self) -> bool:
        return self.group == "binary" and "A_WIDTH" in self.params

    def port_widths(self, int_params: IntParams, direction: PortDirection) -> dict[PortName, int]:
        module = self.with_params(int_params)
        ports = [module.wire(port) for port in module.ports]
        return {unescaped(port.name): port.width for port in ports if port.port_input == (direction == "input")}

    def with_params(self, int_params: IntParams) -> ys.Module:
        overrides = ys.IdstringToConstDict()
        for param in self.module.avail_parameters:
            if unescaped(param) in int_params:
                overrides[param] = ys.Const(int_params[unescaped(param)], INT_PARAM_WIDTH)
        return cell_library().module(self.module.derive(cell_library(), overrides))


@cache
def load_cell_specs() -> dict[CellType, CellSpec]:
    return {
        cell_type: CellSpec(cell_type, group, module)
        for cell_type, group in cell_groups().items()
        if (module := cell_library().module(cell_type)) is not None
    }


def cell_groups() -> dict[CellType, CellGroup]:
    with TemporaryDirectory() as directory:
        path = Path(directory) / "cells.json"
        ys.Design().run_pass(f"help -dump-cells-json {path}")
        types_by_group = json.loads(path.read_text())["groups"]
    return {cell_type: group for group, cell_types in types_by_group.items() for cell_type in cell_types}
