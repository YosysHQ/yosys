#!/usr/bin/env python3

from __future__ import annotations
import fileinput
import json
import re
from pathlib import Path

# parameter [signed] [range] NAME = DEFAULT;
PARAM = re.compile(
    r"\s*parameter\s+(?P<signed>signed\s+)?(?:\[[^\]]*\]\s*)?(?P<name>\w+)\s*=\s*(?P<default>[^;]+);"
)
# input|output|inout [reg] [[MSB:LSB]] NAME, NAME [= INIT];
PORT = re.compile(
    r"\s*(?P<direction>input|output|inout)\s+(?:reg\s+)?"
    r"(?:\[(?P<msb>[^:\]]+):(?P<lsb>[^\]]+)\]\s*)?"
    r"(?P<names>\w+(?:\s*,\s*\w+)*)\s*(?:=[^;]*)?;"
)

def width(msb: str | None, lsb: str | None) -> str:
    """[WIDTH-1:0] -> WIDTH, no range -> 1"""
    if msb is None or lsb is None:
        return "1"
    msb, lsb = msb.strip(), lsb.strip()
    if lsb != "0":
        return f"({msb})-({lsb})+1"
    if m := re.fullmatch(r"(.*?)\s*-\s*1", msb):
        return m.group(1)
    return f"{msb}+1"

class SimHelper:
    name: str = ""
    title: str = ""
    ports: str = ""
    source: str = ""
    desc: list[str]
    code: list[str]
    group: str = ""
    ver: str = "1"
    tags: list[str]
    params: dict[str, dict[str, str | bool]]
    port_info: dict[str, dict[str, str]]

    def __init__(self) -> None:
        self.desc = []
        self.tags = []
        self.params = {}
        self.port_info = {}

    def __str__(self) -> str:
        printed_fields = [
            "name", "title", "ports", "source", "desc", "code", "group", "ver",
            "tags",
        ]
        # generate C++ struct
        val = f"cell_help[{json.dumps(self.name)}] = "
        val += "{\n"
        for field in printed_fields:
            field_val = getattr(self, field)
            if isinstance(field_val, list):
                field_val = "\n".join(field_val)
            field_val = field_val.strip()
            val += f'  {json.dumps(field_val)},\n'
        val += "  {\n"
        for name, param in self.params.items():
            signed = "true" if param["signed"] else "false"
            val += f'    {{{json.dumps(name)}, {json.dumps(param["default"])}, {signed}}},\n'
        val += "  },\n  {\n"
        for name in (p for p in self.header_ports() if p in self.port_info):
            port = self.port_info[name]
            val += f'    {{{json.dumps(name)}, {json.dumps(port["direction"])}, {json.dumps(port["width"])}}},\n'
        val += "  },\n"
        val += "};\n"
        return val

    def header_ports(self) -> list[str]:
        return [p.strip() for p in self.ports.strip("()").split(",") if p.strip()]

    def parse_decl(self, line: str) -> None:
        if m := PARAM.match(line):
            self.params[m["name"]] = {"default": m["default"].strip(), "signed": bool(m["signed"])}
        elif m := PORT.match(line):
            for port in (n.strip() for n in m["names"].split(",")):
                if port in self.header_ports() and port not in self.port_info:
                    self.port_info[port] = {"direction": m["direction"], "width": width(m["msb"], m["lsb"])}

def simcells_reparse(cell: SimHelper):
    # cut manual signature
    cell.desc = cell.desc[3:]

    # code-block truth table
    new_desc = []
    indent = ""
    for line in cell.desc:
        if line.startswith("Truth table:"):
            indent = "   "
            new_desc.pop()
            new_desc.extend(["::", ""])
        new_desc.append(indent + line)
    cell.desc = new_desc

    # set version
    cell.ver = "2a"

simHelper = SimHelper()

for line in fileinput.input():
    line = line.rstrip()
    # special comments
    if line.startswith("//-"):
        simHelper.desc.append(line[4:] if len(line) > 4 else "")
    elif line.startswith("//* "):
        _, key, val = line.split(maxsplit=2)
        setattr(simHelper, key, val)

    # code parsing
    if line.startswith("module "):
        clean_line = line[7:].replace("\\", "").replace(";", "")
        simHelper.name, simHelper.ports = clean_line.split(maxsplit=1)
        simHelper.code = []
        short_filename = Path(fileinput.filename()).name
        simHelper.source = f'{short_filename}:{fileinput.filelineno()}'
    elif not line.startswith("endmodule"):
        simHelper.parse_decl(line)
        line = "    " + line
    try:
        simHelper.code.append(line.replace("\t", "    "))
    except AttributeError:
        # no module definition, ignore line
        pass
    if line.startswith("endmodule"):
        short_filename = Path(fileinput.filename()).name
        if simHelper.ver == "1" and short_filename == "simcells.v":
            # default simcells parsing
            simcells_reparse(simHelper)

        # check help
        if simHelper.desc and simHelper.ver == "1" and short_filename == "simlib.v" and simHelper.desc[1].startswith('    '):
            simHelper.desc.pop(1)

        # check group
        assert simHelper.group, f"techlibs/common/{simHelper.source}: {simHelper.name} cell missing group"

        # check ports
        missing_ports = [p for p in simHelper.header_ports() if p not in simHelper.port_info]
        assert not missing_ports, f"techlibs/common/{simHelper.source}: {simHelper.name} ports {missing_ports} have no parsed declaration"

        # dump
        print(simHelper)
        # new
        simHelper = SimHelper()
