from hypothesis import strategies as st
from pyosys import libyosys as ys

from config import DesignConfig, IntRange
from design.machine import DesignMachine
from design.pass_machine import (
    PassMachine,
    ignores_unselected_cells,
    is_equivalent,
    leaves_valid_design,
    second_run_adds_no_cells,
)

BALANCED_CELLS = frozenset({"$and", "$or", "$xor", "$add", "$mul"})


class OptMachine(DesignMachine):
    config = DesignConfig(
        const_states=frozenset({"0", "1", "x", "z"}),
        undriven_state=st.sampled_from(["0", "x"]),
    )

    def check(self, design: ys.Design) -> None:
        ys.run_pass("opt -full", design)
        ys.run_pass("check -assert", design)


class OptBalanceMachine(PassMachine):
    command = "opt_balance_tree"
    properties = (
        leaves_valid_design,
        is_equivalent,
        # second_run_adds_no_cells,
        # keeps_kept_cells,
        ignores_unselected_cells,
    )
    config = DesignConfig(
        width_range=IntRange(1, 6),
        concat_part_range=IntRange(1, 1),
        cells=lambda spec: spec.type in BALANCED_CELLS,
    )


class ArithTreeMachine(PassMachine):
    command = "arith_tree"
    properties = (
        leaves_valid_design,
        is_equivalent,
        second_run_adds_no_cells,
        # keeps_kept_cells,
        # ignores_unselected_cells,
    )
    config = DesignConfig(
        width_range=IntRange(1, 6),
        concat_part_range=IntRange(1, 1),
        cells=lambda spec: spec.type in {"$add", "$sub", "$alu"},
    )


# TestOpt = OptMachine.TestCase

TestOptBalance = OptBalanceMachine.TestCase
TestArithTree = ArithTreeMachine.TestCase
