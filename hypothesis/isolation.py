import os
import signal
import sys
import traceback
from collections.abc import Callable


class YosysKilledBySignal(Exception):
    pass


class YosysExitedSilently(Exception):
    pass


class TestRaisedInChild(Exception):
    pass


# os._exit skips Python's own flush, which would drop anything the test printed
def exit_child(code: int) -> None:
    sys.stdout.flush()
    sys.stderr.flush()
    os._exit(code)


# Runs test in a forked child, so a Yosys crash or log_error fails one example instead of killing pytest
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
            exit_child(1)
        exit_child(0)

    os.close(write_fd)
    with os.fdopen(read_fd) as pipe:
        child_traceback = pipe.read()
    _, status = os.waitpid(pid, 0)

    if os.WIFSIGNALED(status):
        raise YosysKilledBySignal(signal.Signals(os.WTERMSIG(status)).name)
    if child_traceback:
        raise TestRaisedInChild(child_traceback)
    if os.WEXITSTATUS(status) != 0:
        raise YosysExitedSilently(f"exit code {os.WEXITSTATUS(status)}, see the Yosys log above")
