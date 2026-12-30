from collections.abc import Callable
from typing import ClassVar

from hypothesis import Phase, settings
from hypothesis.stateful import run_state_machine_as_test

from design.machine import DesignMachine


class Example(DesignMachine):
    built: ClassVar[list[str]] = []

    def run(self, prepare_and_check: Callable[[], None]) -> None:
        super().run(prepare_and_check)
        self.built.append(self.builder.design.to_rtlil_str(only_selected=False))


if __name__ == "__main__":
    # The first examples Hypothesis tries are the simplest, so show the last of a few
    run_state_machine_as_test(Example, settings=settings(max_examples=20, database=None, phases=[Phase.generate]))
    print(Example.built[-1])
