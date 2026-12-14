from dataclasses import dataclass
from typing import ClassVar

from hypothesis import Phase, settings
from hypothesis.stateful import run_state_machine_as_test
from pyosys import libyosys as ys

from design.items import CellItem
from design.machine import DesignMachine


@dataclass(frozen=True)
class BuiltDesign:
    cell_count: int
    rtlil: str


class Example(DesignMachine):
    built: ClassVar[list[BuiltDesign]] = []  # shared across machines, one per example

    def check(self, design: ys.Design) -> None:
        cell_count = sum(isinstance(item, CellItem) for item in self.builder.items)
        self.built.append(BuiltDesign(cell_count, design.to_rtlil_str(only_selected=False)))


if __name__ == "__main__":
    # The first examples Hypothesis tries are the smallest, so show the one with the most cells of a few
    run_state_machine_as_test(Example, settings=settings(max_examples=20, database=None, phases=[Phase.generate]))
    print(max(Example.built, key=lambda design: design.cell_count).rtlil)
