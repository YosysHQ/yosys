from pyosys import libyosys as ys

from isolation import LOG_TAIL_LINES, isolated_failure


# select lists the whole selection after its ERROR line
def test_finds_an_error_far_from_the_end_of_the_log():
    design = ys.Design()
    module = design.addModule("\\top")
    for index in range(2 * LOG_TAIL_LINES):
        module.addWire(f"\\w{index}")
    failure = isolated_failure(lambda: design.run_pass("select -assert-none w:*"))
    assert "Assertion failed" in str(failure)
