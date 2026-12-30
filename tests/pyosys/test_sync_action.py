from pathlib import Path
from pyosys import libyosys as ys

__file_dir__ = Path(__file__).absolute().parent
counter = __file_dir__.parent / "arch" / "common" / "counter.v"

d = ys.Design()
d.run_pass(["read_verilog", str(counter)])
process = next(iter(d.top_module().processes.values()))
actions = [action for sync in process.syncs for action in sync.actions]
assert len(actions) > 0
for lhs, rhs in actions:
	assert lhs.size() == rhs.size()
for action in actions:
	assert len(action) == 2
	assert action.lhs.size() == action.rhs.size()
