from pyosys import libyosys as ys

import yst


@yst.design_test(stage="rtl", config=yst.DesignConfig(const_states=frozenset({"0", "1", "x", "z"})))
def test_opt(design: ys.Design):
    ys.run_pass("equiv_opt opt_merge", design)
    # ys.run_pass("check -assert", design)


@yst.design_test(config=yst.DesignConfig(const_states=frozenset({"0", "1", "x", "z"}), undriven="x"))
def test_opt_with_undef(design: ys.Design):
    ys.run_pass("opt -full", design)
    ys.run_pass("check -assert", design)
