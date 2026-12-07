"""Lower a generated Program into an Amaranth module."""

import operator

import amaranth.hdl as am
from amaranth.lib import wiring
from amaranth.lib.wiring import In, Out

from .ir import *

UNOPS = {"invert": operator.invert, "neg": operator.neg, "bool": lambda a: a.bool()}
BINOPS = {"and": operator.and_, "or": operator.or_, "xor": operator.xor, "add": operator.add, "sub": operator.sub}
CMPS = {
    "eq": operator.eq,
    "ne": operator.ne,
    "lt": operator.lt,
    "le": operator.le,
    "gt": operator.gt,
    "ge": operator.ge,
}


def lower_expr(e: Expr, signals: list[am.Signal]):
    lo = lambda x: lower_expr(x, signals)
    match e:
        case Const(value):
            return am.Const(value)
        case Ref(sig):
            return signals[sig]
        case Unop(op, a):
            return UNOPS[op](lo(a))
        case Binop(op, a, b):
            return BINOPS[op](lo(a), lo(b))
        case Cmp(op, a, b):
            return CMPS[op](lo(a), lo(b))
        case Reduce(op, a):
            return getattr(lo(a), op)()
        case Mux(sel, a, b):
            return am.Mux(lo(sel), lo(a), lo(b))
        case Shift(op, a, amount):
            return lo(a) << amount if op == "shl" else lo(a) >> amount
        case Bit(a, index):
            return lo(a)[index]
        case Slice(a, offset, length):
            return lo(a)[offset : offset + length]
        case Rotate(dir, a, amount):
            return lo(a).rotate_left(amount) if dir == "left" else lo(a).rotate_right(amount)
        case Flip(a):
            return lo(a)[::-1]
        case Cat(parts):
            return am.Cat(*map(lo, parts))
        case Repeat(a, count):
            return lo(a).replicate(count)
        case _:
            raise TypeError(f"unknown expr {e!r}")


def shape(x: Decl) -> am.Shape:
    return am.signed(x.width) if x.signed else am.unsigned(x.width)


def name(i: SigId, x: Decl) -> str:
    return f"{x.kind}{i}"


class Top(wiring.Component):
    def __init__(self, program: Program):
        self.program = program
        self.decls = program.decls.all

        self.ports: dict[str, wiring.Member] = {}
        self.internals: dict[str, tuple[am.Shape, int]] = {}
        for i, x in enumerate(self.decls):
            self.declare(name(i, x), x)

        super().__init__(wiring.Signature(self.ports))
        self.signals = [self.signal_init(name(i, x)) for i, x in enumerate(self.decls)]

    def declare(self, n: str, x: Decl) -> None:
        match x:
            case Input():
                self.ports[n] = In(shape(x))
            case Output():
                self.ports[n] = Out(shape(x))
            case Wire():
                self.internals[n] = (shape(x), 0)
            case Reg(init=init):
                self.internals[n] = (shape(x), init)
            case _:
                raise TypeError(f"unknown declaration {x!r}")

    def signal_init(self, n: str) -> am.Signal:
        if n in self.ports:
            return getattr(self, n)
        internal_shape, init = self.internals[n]
        return am.Signal(internal_shape, name=n, init=init)

    def elaborate(self, platform) -> am.Module:
        m = am.Module()
        signals = self.signals

        def expr(e: Expr):
            return lower_expr(e, signals)

        def assign(body: tuple[Assign, ...]) -> None:
            for a in body:
                domain = "sync" if self.decls[a.target].kind == "reg" else "comb"
                m.d[domain] += signals[a.target].eq(expr(a.expr))

        for block in self.program.blocks:
            match block:
                case Always(body):
                    assign(body)
                case If(cases, default):
                    for i, case in enumerate(cases):
                        with (m.If if i == 0 else m.Elif)(expr(case.cond)):
                            assign(case.body)
                    with m.Else():
                        assign(default)
                case Switch(subject, arms, default):
                    with m.Switch(expr(subject).as_unsigned()):
                        for arm in arms:
                            with m.Case(arm.value):
                                assign(arm.body)
                        with m.Default():
                            assign(default)

        return m
