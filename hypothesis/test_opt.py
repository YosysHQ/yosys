from hypothesis import strategies as st
from pyosys import libyosys as ys

from config import DesignConfig
from design.machine import DesignMachine


class OptMachine(DesignMachine):
    config = DesignConfig(
        const_states=frozenset({"0", "1", "x", "z"}),
        undriven_state=st.sampled_from(["0", "x"]),
    )

    def check(self, design: ys.Design) -> None:
        ys.run_pass("opt -full", design)
        ys.run_pass("check -assert", design)


TestOpt = OptMachine.TestCase
