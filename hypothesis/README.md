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

See [test_opt.py](test_opt.py) for how to write a test to run via pytest, and [fuzz_opt.py](fuzz_opt.py) for how to run via coverage guided fuzzer.

In a test `DesignMachine` runs `hierarchy` and `check`, then calls your `check` method.

When a test fails, [design/reduce.py](design/reduce.py) runs `bugpoint` on the design, and the report ends with the result as RTLIL. `bugpoint` calls your `check` in a new process, so:

- Define the machine at the top level of a module
- Use only the `design` that `check` gets, not `self.builder`

### Testing a pass

`PassMachine` in [design/pass_machine.py](design/pass_machine.py) checks what any optimization pass should do, such as keeping the design equivalent and leaving unselected cells alone. Half of the designs run the pass on a random selection instead of everything. Set `command` to the pass. Every property is checked by default, set `properties` to check only some.

### Fuzzing

From `hypothesis`:

```bash
uv run python fuzz_opt.py corpus/ -len_control=0 -max_total_time=600
uv run python fuzz_opt.py crash-<hash>
```

The second command replays one crash. Arguments go to libFuzzer.
