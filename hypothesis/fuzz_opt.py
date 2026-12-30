# Fuzz OptBalanceMachine with Atheris (libFuzzer) instead of pytest. See README.md.

import os
import sys
from pathlib import Path

import atheris

from libfuzzer import reexec_with_libfuzzer_preloaded

reexec_with_libfuzzer_preloaded()  # so libyosys's coverage reaches the fuzzer, see libfuzzer.py

os.environ["YOSYS_ABORT_ON_LOG_ERROR"] = "1"

import yst
from test_opt import OptBalanceMachine


def make_missing_corpus_dirs(libfuzzer_args: list[str]) -> None:
    for arg in libfuzzer_args:
        if not arg.startswith("-") and not Path(arg).exists():
            Path(arg).mkdir(parents=True)


if __name__ == "__main__":
    make_missing_corpus_dirs(sys.argv[1:])
    atheris.Setup(sys.argv, yst.fuzz_target(OptBalanceMachine))
    atheris.Fuzz()
