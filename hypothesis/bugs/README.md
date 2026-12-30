# Bugs

Yosys bugs found while building the generator. Each script fails until its bug is fixed.

```bash
timeout 10 yosys -s bugs/xprop_latch.ys
```

The `.ys` scripts were last run on `6f64d9533`. All still fail.

## Crashes and hangs

### [chformal_early_hang.ys](chformal_early_hang.ys)

- **Bug:** `chformal -early` never finishes
- **Trigger:** an `$assert` whose `A` and `EN` come from registers that feed themselves
- **Cause:** the `while (true)` at `passes/cmds/chformal.cc:304` moves `A` and `EN` back through registers, and doesn't notice a cycle
- **Found by:** random designs with random passes. Two runs never ended

### [xprop_latch.ys](xprop_latch.ys)

- **Bug:** `xprop` aborts with `vector::_M_range_check`
- **Trigger:** any latch or `$sr`
- **Cause:** `passes/cmds/xprop.cc:314` reads `ff.sig_d`, which is empty for cells without a clock
- **Found by:** random designs with random passes. The most common failure by far

### [extract_fa_mux_select.ys](extract_fa_mux_select.ys)

- **Bug:** `extract_fa -ha` fails an assert at `kernel/consteval.h:84`. It also misses half adders whose XOR is a `$_MUX_`
- **Trigger:** a `$_MUX_` or `$_NMUX_` with `A` and `S` driven by the same constant cell
- **Cause:** the port list at `passes/techmap/extract_fa.cc:265` leaves out `S`. Adding it fixes both
- **Found by:** random designs with random passes, then shrunk by Hypothesis
- **Maybe related:** [#5720](https://github.com/YosysHQ/yosys/issues/5720) reports the same assert, on a design that fails `check -assert`

### [check_zero_width.ys](check_zero_width.ys)

- **Bug:** `check` fails an assert at `passes/cmds/check.cc:230`
- **Trigger:** a reduce, logic or compare cell with a zero-width `Y`
- **Cause:** `reduce_op`, `logic_op` and `compare_op` in `kernel/celledges.cc` always add an edge to `Y[0]`
- **Found by:** random designs with zero-width ports, which the generator doesn't make by default

## Wrong results

### [check_gate_level_loop.ys](check_gate_level_loop.ys)

- **Bug:** `check` misses loops through gate-level latches and async set, reset and load
- **Trigger:** `$_DLATCH_P_` with `D` driven by the inverse of `Q`. The same loop through `$dlatch` is reported
- **Cause:** `ff_op` in `kernel/celledges.cc` only knows the word-level latch types and port names
- **Found by:** trying a loop through every register port, to see which ones the generator has to avoid

### [check_set_clr_bits.ys](check_set_clr_bits.ys)

- **Bug:** `check` reports loops that don't exist, and misses real ones
- **Trigger:** a loop through `SET` or `CLR` on a register wider than one bit
- **Cause:** `ff_op` treats `SET[0]` and `CLR[0]` as driving every bit of `Q`, and ignores the other bits
- **Found by:** reading `ff_op` for the bug above

## Missed optimizations

### [opt_expr_clkinv.ys](opt_expr_clkinv.ys)

- **Bug:** `opt_expr` doesn't fold inverters into gate-level registers
- **Trigger:** `$_NOT_` on the clock of a `$_DFF_P_`. The same inverter folds into a `$dff`
- **Cause:** `stdcells_mem` at `kernel/newcelltypes.cc:484` is an empty set, so `opt_expr` skips the code that does this
- **Found by:** coverage. The block was never reached

### [opt_expr_tbuf.ys](opt_expr_tbuf.ys)

- **Bug:** `opt_expr` doesn't simplify tristate buffers
- **Trigger:** `$_TBUF_` or `$tribuf` with a constant enable
- **Cause:** `passes/opt/opt_expr.cc:528` only keeps evaluable cells, so the tristate block at line 1192 never runs
- **Found by:** coverage. The block was never reached

### [wreduce_hdlname.ys](wreduce_hdlname.ys)

- **Bug:** `wreduce` doesn't narrow wires that have `hdlname` or `scopename`
- **Trigger:** `flatten` before `wreduce`, because it adds `hdlname`. The same wire shrinks without the attribute
- **Cause:** `count_nontrivial_wire_attrs` at `passes/opt/wreduce.cc:456` counts them. The copy in `passes/opt/clean/wires.cc` skips both
- **Found by:** running random passes with and without `src` and `hdlname`, and comparing the results

## Attributes

### [opt_keep.ys](opt_keep.ys)

- **Bug, or maybe intended:** `opt_expr`, `opt_muxtree`, `opt_reduce`, `wreduce` and `share` remove cells that have `keep`
- **Trigger:** any cell they can simplify away
- **Cause:** they check `keep` on wires at most, except for one inverter case in `opt_expr`. `opt_clean`, `opt_merge` and `opt_dff` check cells too
- **Found by:** random designs with random passes, checking that kept cells survive
- **To decide:** `docs/source/using_yosys/verilog.rst` says kept objects should never be removed. [#4272](https://github.com/YosysHQ/yosys/issues/4272) says preserving exact structure goes beyond `keep`

### [opt_src_loss.ys](opt_src_loss.ys)

- **Bug:** `opt_expr`, `opt_reduce` and `opt_balance_tree` create objects without `src`
- **Trigger:** `opt_expr -fine` splitting a cell into groups of bits, `$pmux` inputs with the same data, or any rebalanced tree
- **Cause:** `src` isn't copied at `opt_expr.cc:232`, `opt_expr.cc:303`, `opt_reduce.cc:138`, `opt_balance_tree.cc:109` and `opt_balance_tree.cc:144`
- **Found by:** random designs where every object has a `src`, checking that new ones get one
- **Also:** `clk2fflogic`, `async2sync`, `aigmap`, `bufnorm`, `techmap` and others do this more often. `YOSYS_DEBUG_SRC_LOSS` reports it

## pyosys

Last run on a build from Dec 14, not on `9fd72f7d9`. Run these with `python` and pyosys on `PYTHONPATH`.

- [pyosys_cells.py](pyosys_cells.py): `module.cells()` and `module.wires()` raise `TypeError`, because `ObjRange` isn't bound. `selected_cells()` works
- [pyosys_case_actions.py](pyosys_case_actions.py): changes to `process.root_case.actions` are lost, because the getter returns a copy. This blocks generating processes

## Hypothesis

Last run on 6.170.14 and 6.179.0, the latest release. Run it with `python`, it takes about 40 s.

### [hypothesis_dead_steps.py](hypothesis_dead_steps.py)

- **Bug:** shrinking a state machine stops early, and keeps steps that don't matter
- **Trigger:** steps that draw different amounts of data. 15 of 40 runs end with more than the one item needed
- **Cause:** simplifying a step can lose the failure, and then the machine runs on past the allowed length. `try_trivial_spans` in `internal/conjecture/shrinker.py` gives up on that overrun, and skips the retry that would remove the step
- **Fix:** rerun without the length limit, as `try_shrinking_nodes` in the same file already does. With that, 0 of 40 runs get stuck
- **Found by:** designs that shrank to a few dead cells
