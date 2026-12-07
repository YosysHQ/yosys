from hypothesis import given, settings
from pyosys import libyosys as ys

import yst


@settings(max_examples=50, deadline=None)
@given(design=yst.designs(stage="proc"))
def test_opt_fast(design: ys.Design):
    ys.run_pass("equiv_opt -assert opt -fast", design)
