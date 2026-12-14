import os
import signal
import sys
import traceback
from collections.abc import Callable


class YosysCrashed(Exception):
    pass  # killed by a signal, e.g. a segfault in libyosys


class YosysExited(Exception):
    pass  # exited without a Python error, e.g. log_error or a failed log_assert


class CheckFailed(Exception):
    pass  # the test raised in the child. The message is the child's traceback


# TODO: forking while Yosys worker threads run is unsafe. Fork from a worker started before Yosys spawns threads.
# TODO: a hang in the child hangs the test. Add a timeout, e.g. signal.alarm in the child.
# TODO: every CheckFailed is raised from the same line, so Hypothesis sees distinct child failures as one bug.
# TODO: send the child's Yosys log back for the report, and try bugpoint to reduce crashes.
def run_isolated(test: Callable[[], None]) -> None:
    sys.stdout.flush()
    sys.stderr.flush()
    read_fd, write_fd = os.pipe()
    pid = os.fork()
    if pid == 0:
        os.close(read_fd)
        try:
            test()
        except BaseException:  # noqa: BLE001 - the child must report anything, or it's lost
            os.write(write_fd, traceback.format_exc().encode())
            os._exit(1)
        os._exit(0)

    os.close(write_fd)
    with os.fdopen(read_fd) as pipe:
        child_traceback = pipe.read()
    _, status = os.waitpid(pid, 0)

    if os.WIFSIGNALED(status):
        raise YosysCrashed(signal.Signals(os.WTERMSIG(status)).name)
    if child_traceback:
        raise CheckFailed(child_traceback)
    if os.WEXITSTATUS(status) != 0:
        raise YosysExited(f"exit code {os.WEXITSTATUS(status)}, see the Yosys log above")
