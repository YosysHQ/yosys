import pytest
from hypothesis import settings
from hypothesis.stateful import run_state_machine_as_test
from pyosys import libyosys as ys

from config import DesignConfig, IntRange
from design.machine import DesignMachine
from isolation import IsolatedFailure


# Stands in for a pass that loses cells. If bugpoint left wires undriven, any other cell would fail the same way
class LosesAddMachine(DesignMachine):
    config = DesignConfig(
        width_range=IntRange(1, 4), max_items=6, cells=lambda spec: spec.type in ("$add", "$sub", "$mul")
    )

    def check(self, design: ys.Design) -> None:
        design.run_pass("delete t:$add")
        design.run_pass("check -assert")


def test_reduces_to_the_cell_that_matters():
    with pytest.raises(IsolatedFailure) as failure:
        run_state_machine_as_test(LosesAddMachine, settings=settings(LosesAddMachine.TestCase.settings, database=None))
    report = "\n".join(failure.value.__notes__)
    assert report.count("\n  cell ") == report.count("\n  cell $add ") == 1
