from collections.abc import Collection, Iterable
from itertools import pairwise

from hypothesis import strategies as st
from hypothesis.strategies import SearchStrategy

from cells.draw import cells
from cells.specs import PortName
from config import IntRange
from design.builder import ModuleBuilder
from design.items import CellItem, Concat, NewWire, Operand, OperandSlot, Sink, Slice, operand_width

NEW_WIRE = "new wire"


# Hypothesis shrinks towards the first choice, so the simplest one goes first in every sampled_from and one_of here


@st.composite
def pick_sink(draw, builder: ModuleBuilder, width: int | None = None, taken: Collection[Sink] = ()) -> Sink:
    undriven = [
        wire for wire in builder.awaiting_driver if wire not in taken and (width is None or wire.width == width)
    ]
    choice = draw(st.sampled_from([*undriven, NEW_WIRE]))
    if choice != NEW_WIRE:
        return choice
    return NewWire(width if width is not None else draw(builder.config.wire_widths()))


def pick_operand(
    builder: ModuleBuilder, slot: OperandSlot, already_picked: Collection[Operand]
) -> SearchStrategy[Operand]:
    readable = [wire for wire in builder.wires if wire.width == slot.width and wire not in slot.blocked]
    choices: list[SearchStrategy[Operand]] = [builder.config.consts(slot.width)]
    if builder.can_add_undriven(already_picked):
        choices.append(st.just(NewWire(slot.width)))
    if readable:
        choices.append(st.sampled_from(readable))
    return st.one_of(choices)


@st.composite
def pick_operands(draw, builder: ModuleBuilder, slots: Iterable[OperandSlot]) -> list[Operand]:
    operands: list[Operand] = []
    for slot in slots:
        operands.append(draw(pick_operand(builder, slot, operands)))
    return operands


# Sinks first, so the inputs can avoid every wire the sinks reach
@st.composite
def cell_item(draw, builder: ModuleBuilder) -> CellItem:
    cell = draw(cells(builder.settings.cells, builder.config))
    outputs: dict[PortName, Sink] = {}
    for port, width in cell.port_widths("output").items():
        outputs[port] = draw(pick_sink(builder, width, taken=outputs.values()))

    reached = builder.reachable_from(outputs.values())
    comb_ports = cell.comb_input_ports()
    slots = {
        port: OperandSlot(width, blocked=reached if port in comb_ports else frozenset())
        for port, width in cell.port_widths("input").items()
    }
    operands = draw(pick_operands(builder, slots.values()))
    return CellItem(cell, dict(zip(slots, operands, strict=True)), outputs)


def pick_slice_source(builder: ModuleBuilder, target: Sink) -> SearchStrategy[Operand]:
    blocked = builder.reachable_from([target])
    wide_enough = [wire for wire in builder.wires if wire.width >= target.width and wire not in blocked]
    choices: list[SearchStrategy[Operand]] = []
    if wide_enough:
        choices.append(st.sampled_from(wide_enough))
    if builder.can_add_undriven():
        choices.append(builder.config.wire_widths(at_least=target.width).map(NewWire))
    return st.one_of(choices or [builder.config.consts(target.width)])


@st.composite
def slice_item(draw, builder: ModuleBuilder) -> Slice:
    target = draw(pick_sink(builder))
    source = draw(pick_slice_source(builder, target))
    return Slice(target, source, draw(st.integers(0, operand_width(source) - target.width)))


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
def concat_item(draw, builder: ModuleBuilder) -> Concat:
    target = draw(pick_sink(builder))
    blocked = builder.reachable_from([target])
    part_widths = draw(split_width(target.width, builder.config.concat_part_range))
    slots = [OperandSlot(width, blocked) for width in part_widths]
    return Concat(target, tuple(draw(pick_operands(builder, slots))))
