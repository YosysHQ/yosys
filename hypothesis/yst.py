from collections.abc import Callable
from typing import Any

from hypothesis.stateful import get_state_machine_test

from design.machine import DesignMachine


# Never isolated, so libFuzzer sees Yosys coverage and handles crashes itself
def fuzz_target(machine: type[DesignMachine]) -> Callable[[bytes], None]:
    class InProcess(machine):
        def run(self, prepare_and_check: Callable[[], None]) -> None:
            prepare_and_check()

    test: Any = get_state_machine_test(InProcess)  # @given adds .hypothesis at runtime

    def fuzz_one_input(data: bytes) -> None:
        test.hypothesis.fuzz_one_input(data)

    return fuzz_one_input
