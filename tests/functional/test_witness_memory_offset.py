import importlib.util
import json
import os
import shutil
import subprocess

import pytest

# memories with a nonzero start_offset, yw names their words by address (#6693)

YOSYS = os.environ.get("YOSYS", "../../yosys")
SMTBMC = os.environ.get("YOSYS_SMTBMC", "../../yosys-smtbmc")
# common.mk prefixes it with @
WITNESS = os.environ.get("YOSYS_WITNESS", "../../yosys-witness").lstrip("@")

needs_z3 = pytest.mark.skipif(shutil.which("z3") is None, reason="z3 not available")
needs_btormc = pytest.mark.skipif(shutil.which("btormc") is None, reason="btormc not available")
# yosys-witness needs click
needs_click = pytest.mark.skipif(importlib.util.find_spec("click") is None, reason="click not available")

# (first, last, address the counterexample needs)
RANGES = {"pos": (1, 4, 4), "neg": (-2, 1, -1), "one": (5, 5, 5)}
# size 1 init and bounds were right before
OFFSET_RANGES = {name: RANGES[name] for name in ("pos", "neg")}

ROM = """module top (input signed [3:0] ra);
	reg [3:0] mem [{first}:{last}];
	integer i;
	initial for (i = {first}; i <= {last}; i = i + 1) mem[i] = i;
	always @* if (ra >= {first} && ra <= {last}) assert (mem[ra] == ra);
endmodule
"""

RAM = """module top (input clk, input we, input signed [3:0] wa, input [7:0] wd, input signed [3:0] ra);
	(* nomem2reg *) reg [7:0] mem [{first}:{last}];
	always @(posedge clk) if (we && wa >= {first} && wa <= {last}) mem[wa] <= wd;
	always @* assert (!(ra == {addr} && mem[ra] == 8'h5a));
endmodule
"""


def run(cmd):
    return subprocess.run(cmd, capture_output=True, text=True)


def synth(tmp_path, verilog, out):
    vfile = tmp_path / "design.v"
    vfile.write_text(verilog)
    result = run([YOSYS, "-Q", "-p", f"read_verilog -formal {vfile}; prep -top top; async2sync; {out}"])
    assert result.returncode == 0, result.stderr
    return vfile


# sim misreads negative addresses, so for neg only the path check counts
def sim_replay(vfile, yw):
    script = f"read_verilog -formal {vfile}; prep -top top; async2sync; sim -zinit -r {yw} -assert"
    return run([YOSYS, "-Q", "-p", script])


def mem_word_paths(yw):
    signals = json.loads(yw.read_text())["signals"]
    return [sig["path"] for sig in signals if sig["path"][0] == "\\mem"]


def write_mem_yw(yw, addr, ra, value):
    # as aiw2yw writes it for memory_map words
    yw.write_text(json.dumps({
        "format": "Yosys Witness Trace",
        "clocks": [],
        "signals": [
            {"path": ["\\ra"], "width": 4, "offset": 0, "init_only": False},
            {"path": ["\\mem", f"\\[{addr}]"], "width": 8, "offset": 0, "init_only": True},
        ],
        "steps": [{"bits": value + format(ra % 16, "04b")}],
    }))


@needs_btormc
@pytest.mark.parametrize("first,last,addr", OFFSET_RANGES.values(), ids=OFFSET_RANGES.keys())
def test_btor_init(tmp_path, first, last, addr):
    btor = tmp_path / "design.btor"
    synth(tmp_path, ROM.format(first=first, last=last), f"write_btor {btor}")
    result = run(["btormc", "-kmax", "0", str(btor)])
    assert result.returncode == 0 and "sat" not in result.stdout, result.stdout + result.stderr


@needs_z3
@pytest.mark.parametrize("mode", ["", "-stbv"], ids=["array", "stbv"])
@pytest.mark.parametrize("first,last,addr", RANGES.values(), ids=RANGES.keys())
def test_smtbmc_yw_write(tmp_path, first, last, addr, mode):
    smt2 = tmp_path / "design.smt2"
    yw = tmp_path / "trace.yw"
    vfile = synth(tmp_path, RAM.format(first=first, last=last, addr=addr), f"write_smt2 {mode} -wires {smt2}")
    result = run([SMTBMC, "-s", "z3", "-t", "2", "--dump-yw", str(yw), str(smt2)])
    assert result.returncode != 0, result.stdout
    assert ["\\mem", f"\\[{addr}]"] in mem_word_paths(yw)
    result = sim_replay(vfile, yw)
    assert "path `mem" not in result.stdout
    assert result.returncode != 0, result.stdout


@needs_z3
@pytest.mark.parametrize("mode", ["", "-stbv"], ids=["array", "stbv"])
@pytest.mark.parametrize("first,last,addr", RANGES.values(), ids=RANGES.keys())
def test_smtbmc_yw_read(tmp_path, first, last, addr, mode):
    smt2 = tmp_path / "design.smt2"
    yw = tmp_path / "trace.yw"
    synth(tmp_path, RAM.format(first=first, last=last, addr=addr), f"write_smt2 {mode} -wires {smt2}")
    # the assert holds only if the yw value lands on mem[addr]
    write_mem_yw(yw, addr, addr, "00000000")
    result = run([SMTBMC, "-s", "z3", "-t", "1", "--yw", str(yw), str(smt2)])
    assert result.returncode == 0, result.stdout + result.stderr


@needs_z3
@pytest.mark.parametrize("first,last,addr", OFFSET_RANGES.values(), ids=OFFSET_RANGES.keys())
def test_smtbmc_yw_read_oob(tmp_path, first, last, addr):
    smt2 = tmp_path / "design.smt2"
    yw = tmp_path / "trace.yw"
    synth(tmp_path, RAM.format(first=first, last=last, addr=addr), f"write_smt2 -wires {smt2}")
    write_mem_yw(yw, first - 1, addr, "01011010")
    result = run([SMTBMC, "-s", "z3", "-t", "1", "--yw", str(yw), str(smt2)])
    assert f"mem[{first - 1}][7:0]: memory address out of bounds" in result.stderr, result.stderr


@needs_btormc
@needs_click
@pytest.mark.parametrize("first,last,addr", RANGES.values(), ids=RANGES.keys())
def test_btor_wit2yw(tmp_path, first, last, addr):
    btor = tmp_path / "design.btor"
    ywmap = tmp_path / "design.ywmap"
    wit = tmp_path / "trace.wit"
    yw = tmp_path / "trace.yw"
    vfile = synth(tmp_path, RAM.format(first=first, last=last, addr=addr), f"setundef -undriven -anyseq; dffunmap; write_btor -ywmap {ywmap} {btor}")
    wit.write_text(run(["btormc", "-kmax", "2", str(btor)]).stdout)
    result = run([WITNESS, "wit2yw", str(wit), str(ywmap), str(yw)])
    assert result.returncode == 0, result.stdout + result.stderr
    assert ["\\mem", f"\\[{addr}]"] in mem_word_paths(yw)
    result = sim_replay(vfile, yw)
    assert "path `mem" not in result.stdout
    assert result.returncode != 0, result.stdout


@needs_click
@pytest.mark.parametrize("line,words", [("[00] 01011010", []), ("01011010", [1, 2, 3])], ids=["unused_index", "whole_array"])
def test_wit2yw_index(tmp_path, line, words):
    btor = tmp_path / "design.btor"
    ywmap = tmp_path / "design.ywmap"
    wit = tmp_path / "trace.wit"
    yw = tmp_path / "trace.yw"
    synth(tmp_path, RAM.format(first=1, last=3, addr=3), f"setundef -undriven -anyseq; dffunmap; write_btor -ywmap {ywmap} {btor}")
    states = json.loads(ywmap.read_text())["states"]
    state = next(i for i, sig in enumerate(states) if isinstance(sig, dict) and sig["path"] == ["\\mem"])
    # index 0 of mem [1:3] is past its last word
    wit.write_text(f"sat\nb0\n#0\n{state} {line} mem@0\n@0\n.\n")
    result = run([WITNESS, "wit2yw", str(wit), str(ywmap), str(yw)])
    assert result.returncode == 0, result.stdout + result.stderr
    assert mem_word_paths(yw) == [["\\mem", f"\\[{word}]"] for word in words]
