"""Hypothesis strategies for Yosys designs.

    @given(design=yst.designs(stage="proc"))
    def test_opt(design: ys.Design): ...

Pipeline: programs() -> Program -> Amaranth -> RTLIL -> read_rtlil -> ys.Design.
"""

from collections.abc import Callable
from dataclasses import dataclass
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import Literal

from amaranth.back import rtlil
from hypothesis import note
from hypothesis.strategies import SearchStrategy
from pyosys import libyosys as ys

from yst_dsl.grammar import programs
from yst_dsl.ir import Program
from yst_dsl.lower import Top

# rtl:  read_rtlil, hierarchy -check -top top
# proc: rtl, then proc
# Both end with check -assert. That catches structural problems, not every pass precondition.
type Stage = Literal["rtl", "proc"]
STAGES: tuple[Stage, ...] = ("rtl", "proc")

TOP = "top"


def elaborate(program: Program) -> str:
    return rtlil.convert(Top(program), name=TOP)


def load_design(source: str, stage: Stage = "rtl") -> ys.Design:
    design = ys.Design()
    with TemporaryDirectory() as directory:
        path = Path(directory) / "input.il"
        path.write_text(source, encoding="utf-8")
        ys.run_pass(f'read_rtlil "{path}"', design)

    ys.run_pass(f"hierarchy -check -top {TOP}", design)
    if stage == "proc":
        ys.run_pass("proc", design)
    ys.run_pass("check -assert", design)
    return design


@dataclass(frozen=True)
class DesignCase:
    program: Program
    stage: Stage = "rtl"

    def to_design(self) -> ys.Design:
        return load_design(elaborate(self.program), self.stage)


def rtlil_designs() -> SearchStrategy[str]:
    return programs().map(elaborate)


def designs(stage: Stage = "rtl") -> SearchStrategy[ys.Design]:
    if stage not in STAGES:
        raise ValueError(f"unknown stage {stage!r}, expected one of {STAGES}")
    return programs().map(lambda p: DesignCase(p, stage)).map(DesignCase.to_design)


# TODO: implement @run_ys decorator
# @run_ys # assumes args has a design so it can be noted as input
# def test_opt_merge(d: ys.Design):
#     ys.run_pass("setundef -undriven -undef", d)
#     ys.run_pass("equiv_opt -assert opt_merge", d)


# func: fn(ys.Design) where func is a hypothesis test
# idk how to implement exactly, maybe as something like a fork of this process to catch segfaults / errors in libyosys.so
# (since it runs as a DLL so a segfault also crashes the process?)
# **NOTE:** Can maybe also use bugpoint as an automatic reducer
def run_ys(func: Callable[[ys.Design], None], d: ys.Design):
    note(d.to_rtlil_str(only_selected=False))
    ys.log_push()
    # fork somehow here?
    func(d)
    ys.log_pop()


if __name__ == "__main__":
    design = designs(stage="proc").example()
    print(design.to_rtlil_str(only_selected=False))
