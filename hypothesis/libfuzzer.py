# pyosys is built with -fsanitize=fuzzer-no-link and empty coverage hooks (cmake/fuzz.cmake). Preloading libFuzzer
# replaces those hooks, so Yosys's coverage reaches Atheris.
# UBSan's copy, not ASan's: ASan's allocator never frees, and memory hit 2 GB within a minute.

import os
import sys
from pathlib import Path

import atheris

LIBFUZZER = Path(atheris.__file__).parent.parent / "ubsan_with_fuzzer.so"


def reexec_with_libfuzzer_preloaded() -> None:
    preloaded = os.environ.get("LD_PRELOAD", "").split(":")
    if str(LIBFUZZER) in preloaded:
        return
    preload = ":".join([str(LIBFUZZER), *filter(None, preloaded)])
    os.execve(sys.executable, sys.orig_argv, {**os.environ, "LD_PRELOAD": preload})
