
# Currently - in order

- Nodes / Values / ... should have pointers to their parents, then they can just ask directly who the siblings are 
	- How are tuples handled

# Later

- Setup Test Harness
- Set up Coverage Guideded - hypofuzz

# Ideas

## Coverage Guided Test Cases

Yosys has a lot (too many) test cases, all end to end scripts. I had an idea for how to fix.

In a talk by Richard Hipp, he talked about assertions using macros to have different purposes.

Specifically assertions can be used to introduce branches a cov fuzzer must hit. I'm curious if the combination of fuzzing and something like those assertions can be used to remove the need for hyper specific test cases?

Instead of a specific test case & input, can we say here is a script, we expect it to exercise these assertions. Those assertions much be reachable, and still every assertion must be valid.

### Limitations

Some properties will never reach certain cov points, can those be specified somehow? can we say that "this" cov point must be reachable? i.e. this assertion must never be vacuously true
