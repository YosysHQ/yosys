# Fuzz test_opt with Atheris (libFuzzer) instead of pytest. See README.md.
#
#   uv run python fuzz_opt.py corpus/ -max_total_time=600
#   uv run python fuzz_opt.py crash-<hash>      # replay one crash
#
# Arguments after the script go to libFuzzer. The same test, the same generator: only the driver changes.

import os
import sys
from pathlib import Path

import atheris
from atheris.import_hook import instrument_imports

from libfuzzer import reexec_with_libfuzzer_preloaded

reexec_with_libfuzzer_preloaded()  # so libyosys's coverage reaches the fuzzer, see libfuzzer.py

os.environ["YOSYS_ABORT_ON_LOG_ERROR"] = "1"

# Python coverage for our modules only. Instrumenting Hypothesis too would mostly measure Hypothesis.
with instrument_imports(include=["bits", "cells", "config", "design", "isolation", "yst"]):
    import yst
    from test_opt import test_opt


def make_missing_corpus_dirs(libfuzzer_args: list[str]) -> None:
    for arg in libfuzzer_args:
        if not arg.startswith("-") and not Path(arg).exists():
            Path(arg).mkdir(parents=True)


if __name__ == "__main__":
    make_missing_corpus_dirs(sys.argv[1:])
    atheris.Setup(sys.argv, yst.fuzz_target(test_opt))
    atheris.Fuzz()
