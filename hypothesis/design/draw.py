from collections.abc import Collection
from collections.abc import Set as AbstractSet
from itertools import pairwise

from hypothesis import strategies as st

from cells.draw import cells
from cells.specs import PortName
from config import IntRange
from design.builder import ModuleBuilder
from design.items import (
    CellItem,
    Concat,
    NewDriven,
    NewUndriven,
    Operand,
    Sink,
    Slice,
    WireRef,
    comb_input_ports,
    existing_wires,
)
from design.wires import WireId

NEW_WIRE = "new wire"  # pick_sink's choice when it makes a new wire instead of driving an undriven one


@st.composite
def pick_sink(draw, builder: ModuleBuilder, width: int | None = None, taken: Collection[Sink] = ()) -> Sink:
    undriven = [
        wire for wire in builder.undriven if wire not in taken and (width is None or builder.sink_width(wire) == width)
    ]
    choice = draw(st.sampled_from([*undriven, NEW_WIRE]))  # undriven first: it's what this shrinks to
    if choice != NEW_WIRE:
        return choice
    return NewDriven(width if width is not None else draw(builder.config.wire_widths()))


@st.composite
def operand(draw, builder: ModuleBuilder, width: int, blocked: AbstractSet[WireId] = frozenset()) -> Operand:
    readable = [wire for wire in builder.graph.wires if wire.width == width and wire.id not in blocked]
    new_allowed = len(builder.undriven) < builder.config.max_undriven_wires
    kinds = ["const", *(["new"] if new_allowed else []), *(["existing"] if readable else [])]
    match draw(st.sampled_from(kinds)):  # const first: it's what an operand shrinks to
        case "const":
            return draw(builder.config.const_bits(width))
        case "new":
            return NewUndriven(width)
        case _:
            return WireRef(draw(st.sampled_from(readable)).id)


# Sinks first, so the inputs can avoid every wire the sinks reach
@st.composite
def cell_item(draw, builder: ModuleBuilder) -> CellItem:
    cell = draw(cells(builder.cells, builder.config))
    outputs: dict[PortName, Sink] = {}
    for port, width in cell.output_widths().items():
        outputs[port] = draw(pick_sink(builder, width, taken=outputs.values()))

    blocked = builder.graph.reachable_from(existing_wires(outputs.values()))
    comb_ports = comb_input_ports(cell)
    inputs = {
        port: draw(operand(builder, width, blocked if port in comb_ports else frozenset()))
        for port, width in cell.input_widths().items()
    }
    return CellItem(cell, inputs, outputs)


# A wire at least `length` wide that target doesn't reach, or a new undriven one. New past max_undriven_wires only
# when nothing existing is wide enough.
@st.composite
def pick_slice_source(draw, builder: ModuleBuilder, target: Sink, length: int) -> Operand:
    blocked = builder.graph.reachable_from(existing_wires([target]))
    wide_enough = [wire for wire in builder.graph.wires if wire.width >= length and wire.id not in blocked]
    new_allowed = len(builder.undriven) < builder.config.max_undriven_wires
    if wide_enough and not (new_allowed and draw(st.booleans())):
        return WireRef(draw(st.sampled_from(wide_enough)).id)
    return NewUndriven(draw(builder.config.wire_widths(at_least=length)))


@st.composite
def slice_item(draw, builder: ModuleBuilder) -> Slice:
    target = draw(pick_sink(builder))
    length = builder.sink_width(target)
    source = draw(pick_slice_source(builder, target, length))
    source_width = builder.graph.wires[source.wire].width if isinstance(source, WireRef) else source.width
    return Slice(target, source, draw(st.integers(0, source_width - length)), length)


# Part widths, by cutting between bits. The fewest parts is what this shrinks to.
@st.composite
def split_width(draw, width: int, part_range: IntRange) -> list[int]:
    if width == 1:
        return [1]
    min_cuts, max_cuts = min(part_range.min, width) - 1, min(part_range.max, width) - 1
    cuts = draw(st.lists(st.integers(1, width - 1), min_size=min_cuts, max_size=max_cuts, unique=True))
    edges = [0, *sorted(cuts), width]
    return [hi - lo for lo, hi in pairwise(edges)]


@st.composite
def concat_item(draw, builder: ModuleBuilder) -> Concat:
    target = draw(pick_sink(builder))
    blocked = builder.graph.reachable_from(existing_wires([target]))
    part_widths = draw(split_width(builder.sink_width(target), builder.config.concat_part_range))
    return Concat(target, tuple(draw(operand(builder, width, blocked)) for width in part_widths))
