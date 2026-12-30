# Yet to be sorted

- clock / reset
  - single
  - multiple
  - any value
- Handle attributes with restrictions more gracefully
  - init attributes are only valid on wires driven by flops
  - blackbox is only valid on modules ...

# Generator

- Processes: a `DesignMachine` rule that adds one, with switch rules over its targets. Don't add the rule before it works: Hypothesis may enable only that rule, and then discards the test case
  - `bugpoint_checker.py` can't reduce them yet, because `setundef -undriven` rejects modules with processes
- Leave undriven wires undriven, for tests like `setundef`. `check` would have to run without `-assert`
- Drive undriven wires from a slice of an existing signal, which is closer to a real design than a constant
  - `finish` can't draw, so the source has to be drawn when the wire is created
  - The source may later come to depend on the wire. `finish` has to check for that, and fall back to a constant

# Isolation

- Forking while Yosys worker threads run is unsafe. Fork from a worker started before Yosys spawns threads

# Ideas

## Coverage Guided Test Cases

Yosys has a lot (too many) test cases, all end to end scripts. I had an idea for how to fix.

In a talk by Richard Hipp, he talked about assertions using macros to have different purposes.

Specifically assertions can be used to introduce branches a cov fuzzer must hit. I'm curious if the combination of fuzzing and something like those assertions can be used to remove the need for hyper specific test cases?

Instead of a specific test case & input, can we say here is a script, we expect it to exercise these assertions. Those assertions much be reachable, and still every assertion must be valid.

### Limitations

Some properties will never reach certain cov points, can those be specified somehow? can we say that "this" cov point must be reachable? i.e. this assertion must never be vacuously true
