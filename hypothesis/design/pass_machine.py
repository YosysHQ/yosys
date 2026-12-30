from collections import Counter
from collections.abc import Callable, Iterable, Iterator
from itertools import chain, filterfalse

from pyosys import libyosys as ys

from design.attributes import SELECTED
from design.machine import DesignMachine

type PassProperty = Callable[[ys.Design, str], None]


def cells_in(design: ys.Design) -> Iterator[ys.Cell]:
    return (cell for module in design.modules_.values() for cell in module.cells_.values())


def count_types(design: ys.Design) -> Counter[str]:
    return Counter(cell.type.str() for cell in cells_in(design))


def names_of(cells: Iterable[ys.Cell]) -> set[str]:
    return {cell.name.str() for cell in cells}


def kept_cells(design: ys.Design) -> set[str]:
    return names_of(cell for cell in cells_in(design) if cell.has_attribute("\\keep"))


def is_selected(thing: ys.Cell | ys.Wire) -> bool:
    return thing.has_attribute(f"\\{SELECTED}")


# Empty when the design has no selection, because then a pass runs on all of it
def selection_argument(design: ys.Design) -> str:
    wires = (wire for module in design.modules_.values() for wire in module.wires_.values())
    return f"a:{SELECTED}" if any(map(is_selected, chain(cells_in(design), wires))) else ""


def unselected_cells(design: ys.Design) -> set[str]:
    return names_of(filterfalse(is_selected, cells_in(design))) if selection_argument(design) else set()


def leaves_valid_design(design: ys.Design, command: str) -> None:
    design.run_pass(command)
    design.run_pass("check -assert")


def is_equivalent(design: ys.Design, command: str) -> None:
    design.run_pass(f"equiv_opt -assert {command}")


def second_run_adds_no_cells(design: ys.Design, command: str) -> None:
    design.run_pass(command)
    after_first_run = count_types(design)
    design.run_pass(command)
    assert count_types(design) <= after_first_run, f"running {command} again added cells"


def keeps_kept_cells(design: ys.Design, command: str) -> None:
    kept = kept_cells(design)
    design.run_pass(command)
    assert kept <= names_of(cells_in(design)), f"{command} removed a cell marked keep"


def ignores_unselected_cells(design: ys.Design, command: str) -> None:
    unselected = unselected_cells(design)
    design.run_pass("clean -purge")  # many passes end with this, and it ignores their selection
    unselected &= names_of(cells_in(design))
    design.run_pass(command)
    assert unselected <= names_of(cells_in(design)), f"{command} removed an unselected cell"


DEFAULT_PROPERTIES: tuple[PassProperty, ...] = (
    leaves_valid_design,
    is_equivalent,
    second_run_adds_no_cells,
    keeps_kept_cells,
    ignores_unselected_cells,
)


class PassMachine(DesignMachine):
    command: str
    properties: tuple[PassProperty, ...] = DEFAULT_PROPERTIES

    def check(self, design: ys.Design) -> None:
        command = f"{self.command} {selection_argument(design)}".strip()
        for check_property in self.properties:
            design.run_pass("design -push-copy")
            check_property(design, command)
            design.run_pass("design -pop")
