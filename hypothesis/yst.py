# yst is to Yosys designs what hypothesis.strategies (st) is to values: the generators, plus the harness to run tests.

from collections.abc import Callable
from typing import Any, ClassVar
from unittest import TestCase

from hypothesis import settings
from hypothesis import settings as Settings
from hypothesis.stateful import get_state_machine_test
from pyosys import libyosys as ys

from bits import Bits, State
from config import DEFAULT_CONFIG, DesignConfig, IntRange, UndrivenPolicy
from design.lower import STAGES, TOP, Stage, prepare
from design.machine import DesignMachine
from isolation import CheckFailed, YosysCrashed, YosysExited, run_isolated

__all__ = [
    "DEFAULT_CONFIG",
    "STAGES",
    "TOP",
    "Bits",
    "CheckFailed",
    "DesignConfig",
    "DesignMachine",
    "DesignTestCase",
    "IntRange",
    "Stage",
    "State",
    "UndrivenPolicy",
    "YosysCrashed",
    "YosysExited",
    "design_test",
    "fuzz_target",
    "prepare",
    "run_isolated",
]

DEFAULT_SETTINGS = settings(max_examples=50, deadline=None)


# What design_test returns: a TestCase that pytest collects, plus the machine behind it, for fuzz_target
class DesignTestCase(TestCase):
    design_machine: ClassVar[type[DesignMachine]]
    settings: ClassVar[Settings]


def design_test(
    stage: Stage = "rtl",
    config: DesignConfig = DEFAULT_CONFIG,
    isolate: bool = True,
    test_settings: settings = DEFAULT_SETTINGS,
) -> Callable[[Callable[[ys.Design], None]], type[DesignTestCase]]:
    def wrap(test: Callable[[ys.Design], None]) -> type[DesignTestCase]:
        class Machine(DesignMachine):
            def check(self, design: ys.Design) -> None:
                test(design)

        Machine.__name__ = Machine.__qualname__ = test.__name__
        Machine.stage = stage
        Machine.config = config
        Machine.isolate = isolate

        class Case(Machine.TestCase, DesignTestCase):
            design_machine = Machine

        Case.__name__ = Case.__qualname__ = test.__name__
        Case.settings = settings(test_settings, stateful_step_count=config.max_items)
        return Case

    return wrap


# Atheris and HypoFuzz drive a test through fuzz_one_input. This runs a design_test in-process, whatever its isolate
# setting, so libFuzzer sees Yosys coverage and handles crashes itself. See isolation.py.
def fuzz_target(case: type[DesignTestCase]) -> Callable[[bytes], None]:
    class InProcess(case.design_machine):
        isolate = False

    # get_state_machine_test is split out of run_state_machine_as_test for HypoFuzz, to get at the @given test
    test: Any = get_state_machine_test(InProcess, settings=case.settings)  # @given adds .hypothesis at runtime

    def fuzz_one_input(data: bytes) -> None:
        test.hypothesis.fuzz_one_input(data)

    return fuzz_one_input
