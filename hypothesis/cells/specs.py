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
type PortDirection = Literal["input", "output", "inout"]
type Expr = str  # Python, over param names, e.g. "WIDTH*S_WIDTH"


@dataclass(frozen=True)
class PortSpec:
    name: PortName
    direction: PortDirection
    width: Expr


@dataclass(frozen=True)
class CellSpec:
    type: CellType
    group: CellGroup
    params: tuple[ParamName, ...]
    ports: tuple[PortSpec, ...]

    def port_widths(self, params: Mapping[ParamName, int]) -> dict[PortName, int]:
        return {port.name: eval(port.width, {}, params) for port in self.ports}


@cache
def load_cell_specs() -> dict[CellType, CellSpec]:
    with TemporaryDirectory() as directory:
        path = Path(directory) / "cells.json"
        ys.run_pass(f"help -dump-cells-json {path}", ys.Design())
        cells_json = json.loads(path.read_text())

    group_of_type: dict[CellType, CellGroup] = {}
    for group, cell_types in cells_json["groups"].items():
        for cell_type in cell_types:
            group_of_type[cell_type] = group

    return {
        cell_type: parse_cell_spec(cell_type, group_of_type[cell_type], cell_json)
        for cell_type, cell_json in cells_json["cells"].items()
    }


def parse_cell_spec(cell_type: CellType, group: CellGroup, cell_json: dict) -> CellSpec:
    ports = tuple(PortSpec(name, port["direction"], port["width"]) for name, port in cell_json["port_info"].items())
    return CellSpec(cell_type, group, tuple(cell_json["params"]), ports)
