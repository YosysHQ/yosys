from typing import Literal

from pyosys import libyosys as ys

from bits import Bits
from design.builder import ModuleBuilder
from design.items import CellItem, Concat, NewDriven, NewUndriven, Operand, Sink, Slice, WireRef
from design.wires import Wire

# rtl:  hierarchy -check -top top, check -assert
# proc: rtl, plus proc before the check
type Stage = Literal["rtl", "proc"]
STAGES: tuple[Stage, ...] = ("rtl", "proc")

TOP = "top"
INT_PARAM_WIDTH = 32


def prepare(design: ys.Design, stage: Stage = "rtl") -> ys.Design:
    ys.run_pass(f"hierarchy -check -top {TOP}", design)
    if stage == "proc":
        ys.run_pass("proc", design)
    ys.run_pass("check -assert", design)
    return design


YS_STATES = {"0": ys.State.S0, "1": ys.State.S1, "x": ys.State.Sx, "z": ys.State.Sz}


def ys_bits(bits: Bits) -> ys.Const:
    return ys.Const([YS_STATES[state] for state in bits.states_lsb_first])


def ys_param(value: int | Bits) -> ys.Const:
    match value:
        case Bits():
            return ys_bits(value)
        case int():
            return ys.Const(value, INT_PARAM_WIDTH)


def lower(builder: ModuleBuilder, name: str = TOP) -> ys.Design:
    design = ys.Design()
    ys_module = design.addModule(f"\\{name}")

    def add_wire(wire: Wire) -> ys.Wire:
        ys_wire = ys_module.addWire(f"\\w{wire.id}", wire.width)
        ys_wire.port_input = wire.port == "input"
        ys_wire.port_output = wire.port == "output"
        return ys_wire

    ys_wires = list(map(add_wire, builder.graph.wires))

    def sigspec(operand: Operand) -> ys.SigSpec:
        match operand:
            case Bits():
                return ys.SigSpec(ys_bits(operand))
            case WireRef(wire):
                return ys.SigSpec(ys_wires[wire])
            case NewUndriven():
                raise AssertionError("NewUndriven is resolved by ModuleBuilder.add")

    def wire_sigspec(sink: Sink) -> ys.SigSpec:
        assert not isinstance(sink, NewDriven), "NewDriven is resolved by ModuleBuilder.add"
        return ys.SigSpec(ys_wires[sink])

    def drive(target: Sink, value: ys.SigSpec) -> None:
        ys_module.connect(wire_sigspec(target), value)

    for index, item in enumerate(builder.items):
        match item:
            case CellItem(cell, inputs, outputs):
                ys_cell = ys_module.addCell(f"\\{cell.spec.type[1:]}_{index}", cell.spec.type)  # $add -> \add_3
                for param, value in cell.params.items():
                    ys_cell.setParam(f"\\{param}", ys_param(value))
                for port, operand in inputs.items():
                    ys_cell.setPort(f"\\{port}", sigspec(operand))
                for port, sink in outputs.items():
                    ys_cell.setPort(f"\\{port}", wire_sigspec(sink))
            case Slice(target, WireRef(source), offset, length):
                assert length == builder.sink_width(target), "a slice drives its whole target"
                drive(target, ys.SigSpec(ys_wires[source], offset, length))
            case Concat(target, parts_lsb_first):
                value = ys.SigSpec()
                for part in parts_lsb_first:
                    value.append(sigspec(part))
                drive(target, value)

    ys_module.fixup_ports()
    return design
