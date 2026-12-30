# bugpoint runs this instead of yosys, as: bugpoint_checker.py -qq -L <log> -p <module>:<machine> <design>.il

import sys
from functools import partial
from pathlib import Path
from pkgutil import resolve_name

from pyosys import libyosys as ys

from design.reduce import ORIGIN, REDUCED, SAME_BUG, show_status
from isolation import TIMEOUT_SECONDS, isolated_failure

# Longer than the final run's limit, so a design that times out here times out there too
ATTEMPT_SECONDS = TIMEOUT_SECONDS + 1


def count_try() -> int:
    with open("tries", "a") as tries:
        tries.write(".")
        return tries.tell()


def main(machine_name: str, rtlil: str) -> int:
    machine = resolve_name(machine_name)
    design = ys.Design()
    design.run_pass(f"read_rtlil {rtlil}")
    # bugpoint leaves undriven wires and x behind. A test could fail because of those, which isn't the bug
    design.run_pass("setundef -undriven -expose")
    if "x" not in machine.config.const_states:
        design.run_pass("setundef -zero")
    # bugpoint also adds ports with private names, which passes like equiv_make ignore
    design.run_pass("rename -enumerate")

    cells = sum(module.cells_size() for module in design.selected_modules())
    show_status(f" reducing: {cells} cells, {count_try()} tries")

    failure = isolated_failure(partial(machine().prepare_and_check, design), ATTEMPT_SECONDS)
    if failure is None or failure.origin != Path(ORIGIN).read_text():
        print(f"Not the same bug: {failure}")
        return 0
    empty_connection = "  connect { } { }\n"  # bugpoint leaves one for every wire it removes from a connection
    saving = Path("saving.il")
    saving.write_text(design.to_rtlil_str(only_selected=False).replace(empty_connection, ""))
    saving.replace(REDUCED)  # bugpoint can run out of time halfway through a write
    return SAME_BUG


if __name__ == "__main__":
    _, _, _, _, _, machine_name, rtlil = sys.argv
    sys.exit(main(machine_name, rtlil))
