# Hypothesis Fuzzer

## Requirements

- UV
- Remaining parts needed for CMake build

## Instructions

From the repo root:

1. Build Yosys and pyosys, and put pyosys on `PYTHONPATH`: `. tests/hypothesis/build.bash`
2. Run the tests: `uv run pytest` from `tests/hypothesis`
3. To run the example: `uv run python example.py` from `tests/hypothesis`
