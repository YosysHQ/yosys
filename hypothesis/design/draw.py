from collections.abc import Collection
from itertools import chain, pairwise

from hypothesis import strategies as st
from hypothesis.strategies import SearchStrategy
from pyosys import libyosys as ys

from cells.draw import CellInstance, cell_instance, cells, params_to_read
from cells.specs import CellSpec, PortName
from config import IntRange
from design.builder import ModuleBuilder
from design.items import CellItem, Concat, NewWire, Operand, OperandSlot, Sink, Slice


def pick_sink(builder: ModuleBuilder, width: int, taken: Collection[Sink]) -> SearchStrategy[Sink]:
    undriven = [wire for wire in builder.awaiting_driver if wire.width == width and wire not in taken]
    return st.sampled_from([*undriven, NewWire(width)])


def slices(wire: ys.Wire, width: int) -> SearchStrategy[Slice]:
    return st.integers(0, wire.width - width).map(lambda offset: Slice(wire, offset, width))


def pick_operand(
    builder: ModuleBuilder, slot: OperandSlot, already_picked: Collection[Operand]
) -> SearchStrategy[Operand]:
    readable = [wire for wire in builder.wires if wire.width >= slot.width and wire not in slot.blocked]
    whole_wires = [Slice(wire, 0, slot.width) for wire in readable if wire.width == slot.width]
    if whole_wires and builder.settings.prefer_whole_wires:
        return st.sampled_from(whole_wires)
    choices: list[SearchStrategy[Operand]] = [builder.config.consts(slot.width)]
    if builder.can_add_undriven(already_picked):
        choices.append(st.just(NewWire(slot.width)))
    if readable:
        choices.append(st.sampled_from(readable).flatmap(lambda wire: slices(wire, slot.width)))
    return st.one_of(choices)


@st.composite
def split_width(draw, width: int, part_count: IntRange) -> list[int]:
    if width == 1:
        return [1]
    cut_positions = st.integers(1, width - 1)
    fewest_cuts = min(part_count.min, width) - 1
    most_cuts = min(part_count.max, width) - 1
    cuts = draw(st.lists(cut_positions, min_size=fewest_cuts, max_size=most_cuts, unique=True))
    return [end - start for start, end in pairwise([0, *sorted(cuts), width])]


@st.composite
def pick_concat(draw, builder: ModuleBuilder, slot: OperandSlot, already_picked: Collection[Operand]) -> Concat:
    concat: Concat = []
    for width in draw(split_width(slot.width, builder.config.concat_part_range)):
        part_slot = OperandSlot(width, slot.blocked)
        concat.append(draw(pick_operand(builder, part_slot, [*already_picked, *concat])))
    return concat


# Sinks first, so the inputs can avoid every wire the sinks reach
@st.composite
def cell_item(draw, builder: ModuleBuilder) -> CellItem:
    cell = draw(cells(builder.settings.cells, builder.config))
    outputs: dict[PortName, Sink] = {}
    for port, width in cell.port_widths("output").items():
        outputs[port] = draw(pick_sink(builder, width, taken=outputs.values()))

    return draw(connect_inputs(builder, cell, outputs, given={}))


@st.composite
def connect_inputs(
    draw,
    builder: ModuleBuilder,
    cell: CellInstance,
    outputs: dict[PortName, Sink],
    given: dict[PortName, Concat],
) -> CellItem:
    reached = builder.reachable_from(outputs.values())
    comb_ports = cell.comb_input_ports()
    inputs = dict(given)
    for port, width in cell.port_widths("input").items():
        if port in given:
            continue
        slot = OperandSlot(width, blocked=reached if port in comb_ports else frozenset())
        inputs[port] = draw(pick_concat(builder, slot, already_picked=[*chain(*inputs.values())]))
    return CellItem(cell, inputs, outputs)


@st.composite
def fold_step(draw, builder: ModuleBuilder, spec: CellSpec, accumulator: ys.Wire) -> CellItem:
    cell = draw(cell_instance(spec, builder.config, fixed=params_to_read(spec, accumulator.width)))
    outputs: dict[PortName, Sink] = {port: NewWire(width) for port, width in cell.port_widths("output").items()}
    return draw(connect_inputs(builder, cell, outputs, given={"A": [Slice(accumulator, 0, accumulator.width)]}))
