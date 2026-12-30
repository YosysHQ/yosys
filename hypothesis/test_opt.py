from hypothesis import settings
from hypothesis import strategies as st
from pyosys import libyosys as ys

from config import DesignConfig, IntRange
from design.machine import DesignMachine

BALANCED_CELLS = frozenset({"$and", "$or", "$xor", "$add", "$mul"})


class OptMachine(DesignMachine):
    config = DesignConfig(
        const_states=frozenset({"0", "1", "x", "z"}),
        undriven_state=st.sampled_from(["0", "x"]),
    )

    def check(self, design: ys.Design) -> None:
        ys.run_pass("opt -full", design)
        ys.run_pass("check -assert", design)


class OptBalanceMachine(DesignMachine):
    config = DesignConfig(
        width_range=IntRange(1, 6),
        concat_part_range=IntRange(1, 1),
        cells=lambda spec: spec.type in BALANCED_CELLS,
    )

    def check(self, design: ys.Design) -> None:
        ys.run_pass("equiv_opt -assert opt_balance_tree", design)


class ArithTreeMachine(DesignMachine):
    config = DesignConfig(
        width_range=IntRange(1, 6),
        concat_part_range=IntRange(1, 1),
        cells=lambda spec: spec.type in {"$add", "$sub", "$alu"},
    )

    def check(self, design: ys.Design) -> None:
        ys.run_pass("equiv_opt -assert arith_tree", design)


# TestOpt = OptMachine.TestCase
# TestOptBalance = OptBalanceMachine.TestCase
# TestOptBalance.settings = settings(TestOptBalance.settings, max_examples=500)

TestArithTree = ArithTreeMachine.TestCase
TestArithTree.settings = settings(TestArithTree.settings, max_examples=500)
