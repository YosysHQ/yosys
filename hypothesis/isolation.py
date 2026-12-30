import faulthandler
import os
import re
import resource
import signal
import sys
import traceback
from collections import deque
from collections.abc import Callable
from tempfile import TemporaryFile
from typing import NoReturn, TextIO

TIMEOUT_SECONDS = 10
LOG_TAIL_LINES = 30


# Two failures with the same origin are treated as the same bug
class IsolatedFailure(Exception):
    def __init__(self, message: str, origin: str) -> None:
        super().__init__(message)
        self.origin = origin


class YosysKilledBySignal(IsolatedFailure):
    pass


class YosysTimedOut(IsolatedFailure):
    pass


class YosysExited(IsolatedFailure):
    pass


class TestRaisedInChild(IsolatedFailure):
    pass


def run_isolated(test: Callable[[], None]) -> None:
    if failure := isolated_failure(test):
        raise failure


# Runs test in a forked child, so a Yosys crash, hang or log_error fails one example instead of killing pytest
def isolated_failure(test: Callable[[], None], timeout_seconds: int = TIMEOUT_SECONDS) -> IsolatedFailure | None:
    sys.stdout.flush()
    sys.stderr.flush()
    read_fd, write_fd = os.pipe()
    with TemporaryFile("w+") as log:
        pid = os.fork()
        if pid == 0:
            os.close(read_fd)
            signal.alarm(timeout_seconds)
            run_child(test, log, write_fd)

        os.close(write_fd)
        with os.fdopen(read_fd) as pipe:
            report = pipe.read()
        _, status = os.waitpid(pid, 0)
        log.seek(0)
        # Not always at the start of a line, because Yosys buffers its log but not its errors
        error = "".join(deque(re.findall(r"ERROR: .*", log.read()), maxlen=1))
        log.seek(0)
        log_tail = deque(log, maxlen=LOG_TAIL_LINES)

    failure = describe_failure(status, report, error)
    if failure:
        failure.add_note("".join(["End of the Yosys log:\n", *log_tail]))
    return failure


def run_child(test: Callable[[], None], log: TextIO, report_fd: int) -> NoReturn:
    os.dup2(log.fileno(), 1)
    os.dup2(log.fileno(), 2)
    sys.stdout = sys.stderr = log
    faulthandler.disable()  # pytest turns it on, and it prints a traceback for every crash
    resource.setrlimit(resource.RLIMIT_CORE, (1, 1))  # 1 skips apport, which takes a second per crash. 0 doesn't
    try:
        test()
    except BaseException as error:  # noqa: BLE001 - the child must report anything, or it's lost
        os.write(report_fd, f"{raise_site(error)}\n{traceback.format_exc()}".encode())
        exit_child(1)
    exit_child(0)


# os._exit skips Python's own flush, which would drop anything the test printed
def exit_child(code: int) -> NoReturn:
    sys.stdout.flush()
    os._exit(code)


# Leaves out the message, because pytest adds details of the design to it
def raise_site(error: BaseException) -> str:
    frame = traceback.extract_tb(error.__traceback__)[-1]
    return f"{type(error).__name__} at {frame.filename}:{frame.lineno}"


def describe_failure(status: int, report: str, error: str) -> IsolatedFailure | None:
    if os.WIFSIGNALED(status):
        killer = signal.Signals(os.WTERMSIG(status))
        if killer == signal.SIGALRM:
            return YosysTimedOut("still running at the time limit", origin="timeout")
        return YosysKilledBySignal(killer.name, origin=killer.name)
    if report:
        origin, _, child_traceback = report.partition("\n")
        return TestRaisedInChild(child_traceback, origin)
    if os.WEXITSTATUS(status) != 0:
        return YosysExited(error, origin=re.sub(r"\d+", "", error))  # e.g. "Found 3 problems" is still the same bug
    return None
