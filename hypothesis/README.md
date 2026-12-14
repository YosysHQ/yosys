# Hypothesis Fuzzer

## Requirements

- UV
- Remaining parts needed for CMake build

## Instructions

From the repo root:

1. Build Yosys and pyosys, and put pyosys on `PYTHONPATH`: `. hypothesis/build.sh`
2. Run the tests: `uv run pytest` from `hypothesis`
3. To run the example: `uv run python example.py` from `hypothesis`

## Writing a test

```python
import yst

config = yst.DesignConfig(const_states=frozenset({"0", "1", "x"}))


@yst.design_test(stage="rtl", config=config)
def test_opt(design: ys.Design):
    ys.run_pass("opt -full", design)
    ys.run_pass("check -assert", design)
```

`design_test` turns the function into a pytest (using `DesignMachine`).
Then it lowers it, prepares it for `stage`, and calls the test function.
`DesignConfig` sets widths, port counts, constant states, what happens to undriven wires, and how many items a module gets.
