from collections.abc import Callable

from hypothesis import note, settings
from hypothesis import strategies as st
from hypothesis.stateful import RuleBasedStateMachine, initialize, rule
from pyosys import libyosys as ys

from cells.draw import swarm_enabled_cells
from config import DEFAULT_CONFIG, DesignConfig
from design.builder import TOP, ModuleBuilder
from design.draw import cell_item, concat_item, slice_item
from isolation import run_isolated


# One module per test case. Each rule adds one item, teardown checks the finished module.
class DesignMachine(RuleBasedStateMachine):
    config: DesignConfig = DEFAULT_CONFIG

    def __init_subclass__(cls) -> None:
        super().__init_subclass__()
        cls.TestCase.settings = settings(max_examples=200, deadline=None, stateful_step_count=cls.config.max_items)

    @initialize(data=st.data())
    def setup(self, data):
        inputs = data.draw(self.config.input_widths())
        outputs = data.draw(self.config.output_widths())
        enabled = data.draw(swarm_enabled_cells(self.config))
        self.builder = ModuleBuilder(self.config, enabled, inputs, outputs)

    @rule(data=st.data())
    def add_cell(self, data):
        self.builder.add_cell(data.draw(cell_item(self.builder)))

    @rule(data=st.data())
    def add_slice(self, data):
        self.builder.add_slice(data.draw(slice_item(self.builder)))

    @rule(data=st.data())
    def add_concat(self, data):
        self.builder.add_concat(data.draw(concat_item(self.builder)))

    def check(self, design: ys.Design) -> None:
        pass

    def run(self, prepare_and_check: Callable[[], None]) -> None:
        run_isolated(prepare_and_check)

    def teardown(self):
        if not hasattr(self, "builder"):  # Hypothesis runs teardown even when setup failed
            return
        design = self.builder.finish()
        note(design.to_rtlil_str(only_selected=False))

        def prepare_and_check() -> None:
            design.run_pass(f"hierarchy -check -top {TOP}")
            design.run_pass("check -assert")
            self.check(design)

        self.run(prepare_and_check)
