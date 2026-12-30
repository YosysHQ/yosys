from collections.abc import Callable
from functools import partial

from hypothesis import Phase, Verbosity, settings
from hypothesis import strategies as st
from hypothesis.control import current_build_context
from hypothesis.stateful import RuleBasedStateMachine, initialize, precondition, rule
from pyosys import libyosys as ys

from cells.draw import can_fold, foldable_cells
from cells.specs import CellSpec
from config import DEFAULT_CONFIG, DesignConfig
from design.attributes import attributes
from design.builder import TOP, ModuleBuilder
from design.draw import cell_item, fold_step
from design.reduce import reduce
from design.settings import design_settings
from isolation import isolated_failure, run_isolated


# One module per test case, checked in teardown
class DesignMachine(RuleBasedStateMachine):
    config: DesignConfig = DEFAULT_CONFIG

    def __init_subclass__(cls) -> None:
        super().__init_subclass__()
        cls.TestCase.settings = settings(
            max_examples=200,
            deadline=None,
            stateful_step_count=cls.config.max_items,
            phases=[Phase.reuse, Phase.generate],  # no Phase.shrink, bugpoint reduces the design instead
            verbosity=Verbosity.quiet,  # leaves out every raw draw, which the reduced design makes pointless
        )

    @initialize(data=st.data())
    def setup(self, data):
        inputs = data.draw(self.config.input_widths())
        outputs = data.draw(self.config.output_widths())
        self.builder = ModuleBuilder(self.config, data.draw(design_settings(self.config)), inputs, outputs)
        self.annotate_new_objects(data)

    @rule(data=st.data())
    def add_cell(self, data):
        self.builder.add_cell(data.draw(cell_item(self.builder)))
        self.annotate_new_objects(data)

    @precondition(lambda self: any(map(self.foldable_cells, self.builder.wires)))
    @rule(data=st.data())
    def add_fold(self, data):
        accumulator = data.draw(st.sampled_from([*filter(self.foldable_cells, self.builder.wires)]))
        spec = data.draw(st.sampled_from(self.foldable_cells(accumulator)))
        for _ in range(data.draw(self.config.fold_length_range.values())):
            if not can_fold(spec, accumulator.width, self.config.width_range):
                break
            outputs = self.builder.add_cell(data.draw(fold_step(self.builder, spec, accumulator)))
            self.annotate_new_objects(data)
            accumulator = outputs["Y"]

    def foldable_cells(self, accumulator: ys.Wire) -> list[CellSpec]:
        return foldable_cells(self.builder.settings.cells, accumulator.width, self.config.width_range)

    def annotate_new_objects(self, data) -> None:
        settings = self.builder.settings
        each = attributes(settings.attributes, select_part=settings.select_part)
        self.builder.annotate(data.draw(st.tuples(*(each for _ in self.builder.unannotated))))

    # Use only design, not self.builder. bugpoint calls this in a new process
    def check(self, design: ys.Design) -> None:
        pass

    def prepare_and_check(self, design: ys.Design) -> None:
        design.run_pass(f"hierarchy -check -top {TOP}")
        design.run_pass("check -assert")
        self.check(design)

    def run(self, prepare_and_check: Callable[[], None]) -> None:
        run_isolated(prepare_and_check)

    def teardown(self):
        if not hasattr(self, "builder"):  # Hypothesis runs teardown even when setup failed
            return
        design = self.builder.finish()
        if current_build_context().is_final:
            failure = isolated_failure(partial(self.prepare_and_check, design))
            design = reduce(type(self), design, failure.origin) if failure else design
        try:
            self.run(partial(self.prepare_and_check, design))
        except Exception as failure:
            failure.add_note(design.to_rtlil_str(only_selected=False))
            raise
