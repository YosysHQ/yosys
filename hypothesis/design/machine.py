from collections.abc import Callable

from hypothesis import note
from hypothesis import strategies as st
from hypothesis.stateful import RuleBasedStateMachine, initialize, rule
from pyosys import libyosys as ys

from cells.draw import swarm_enabled_cells
from config import DEFAULT_CONFIG, DesignConfig
from design.builder import ModuleBuilder
from design.draw import cell_item, concat_item, slice_item
from design.lower import Stage, lower, prepare
from isolation import run_isolated


# One module per test case. Each rule adds one item, teardown lowers the module and runs check.
class DesignMachine(RuleBasedStateMachine):
    stage: Stage = "rtl"
    config: DesignConfig = DEFAULT_CONFIG
    isolate: bool = False  # see isolation.py: True for pytest, False under Atheris

    @initialize(data=st.data())
    def setup(self, data):
        inputs = data.draw(self.config.input_widths())
        outputs = data.draw(self.config.output_widths())
        enabled = data.draw(swarm_enabled_cells(self.config))
        self.builder = ModuleBuilder.with_ports(self.config, enabled, inputs, outputs)

    @rule(data=st.data())
    def add_cell(self, data):
        self.builder.add(data.draw(cell_item(self.builder)))

    @rule(data=st.data())
    def add_slice(self, data):
        self.builder.add(data.draw(slice_item(self.builder)))

    @rule(data=st.data())
    def add_concat(self, data):
        self.builder.add(data.draw(concat_item(self.builder)))

    # TODO: add_process, once Process lowers. A rule whose precondition is always False would still be picked by
    # Hypothesis's rule swarm, and a test case where it's the only one enabled gets discarded.

    def check(self, design: ys.Design) -> None:
        pass

    def run(self, prepare_and_check: Callable[[], None]) -> None:
        if self.isolate:
            run_isolated(prepare_and_check)
        else:
            prepare_and_check()

    def teardown(self):
        if not hasattr(self, "builder"):  # Hypothesis runs teardown even when setup failed
            return
        design = lower(self.builder.with_undriven_tied_off())
        note(design.to_rtlil_str(only_selected=False))
        self.run(lambda: self.check(prepare(design, self.stage)))
