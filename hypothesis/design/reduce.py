import os
import sys
from contextlib import suppress
from pathlib import Path
from tempfile import TemporaryDirectory
from warnings import warn

from pyosys import libyosys as ys

from isolation import isolated_failure

CHECKER = Path(__file__).parent.parent / "bugpoint_checker.py"
SAME_BUG = 42  # anything but 1, which a broken checker exits with
ORIGIN = "origin"
REDUCED = "reduced.il"
REDUCE_SECONDS = 300

SAVE_CURSOR = "\0337"
CLEAR_LINE = "\033[K"
RESTORE_CURSOR = "\0338"


# Straight to the terminal, because pytest hides stdout
def show_status(text: str) -> None:
    with suppress(OSError), open("/dev/tty", "w") as terminal:  # there is none in CI
        terminal.write(f"{SAVE_CURSOR}{CLEAR_LINE}{text}{RESTORE_CURSOR}")


def reduce(machine: type, design: ys.Design, origin: str) -> ys.Design:
    with TemporaryDirectory() as directory:
        Path(directory, ORIGIN).write_text(origin)

        def run_bugpoint() -> None:
            os.chdir(directory)
            os.environ["PYTHONPATH"] = os.pathsep.join(map(os.path.abspath, sys.path))
            design.run_pass(
                f"bugpoint -runner {sys.executable} -yosys {CHECKER} "
                f"-command {machine.__module__}:{machine.__qualname__} -expect-return {SAME_BUG}"
            )

        # The checker saves each design it accepts, so running out of time still leaves the best so far
        failure = isolated_failure(run_bugpoint, REDUCE_SECONDS)
        show_status("")
        reduced = Path(directory, REDUCED)
        if not reduced.exists():
            details = "\n".join([str(failure), *getattr(failure, "__notes__", [])])
            warn(f"bugpoint couldn't reduce this design: {details}", stacklevel=2)
            return design
        smallest = ys.Design()
        smallest.run_pass(f"tee -q read_rtlil {reduced}")
        return smallest
