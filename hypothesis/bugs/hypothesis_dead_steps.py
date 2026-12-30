from hypothesis import Phase, seed, settings
from hypothesis import strategies as st
from hypothesis.stateful import RuleBasedStateMachine, rule, run_state_machine_as_test

RUNS = 40
BUGGY_SIZE = 11
items = st.sampled_from([14, 13, 12, BUGGY_SIZE]).flatmap(lambda size: st.tuples(*[st.integers(1, 9)] * size))


class OneItemFails(RuleBasedStateMachine):
    shrunk_to = 0

    def __init__(self):
        super().__init__()
        self.sizes = []

    @rule(item=st.none() | items)
    def add(self, item):
        if item is not None:
            self.sizes.append(len(item))

    def teardown(self):
        if BUGGY_SIZE in self.sizes:
            OneItemFails.shrunk_to = len(self.sizes)  # Hypothesis runs the shrunk example last
            raise ValueError


def items_left(run: int) -> int:
    quick = settings(database=None, stateful_step_count=60, phases=[Phase.generate, Phase.shrink])
    try:
        run_state_machine_as_test(seed(run)(OneItemFails), settings=quick)
    except ValueError:
        pass
    return OneItemFails.shrunk_to


stuck = [left for left in map(items_left, range(RUNS)) if left > 1]
assert not stuck, f"{len(stuck)} of {RUNS} runs kept items that don't matter: {stuck}"
