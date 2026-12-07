from collections.abc import Iterable, Iterator
from dataclasses import dataclass, field, fields
from typing import ClassVar, Literal, Protocol

from hypothesis.strategies import DrawFn

type Symbol = str
type SigId = int
type Kind = Literal["input", "output", "wire", "reg"]

MAX_WIDTH = 64  # widest any expression may be, the width every expression tree starts from

###########
# Nodes
###########


def visit[T: Node](x: object, cls: type[T]) -> Iterator[T]:
    if isinstance(x, cls):
        yield x
    match x:
        case Node():
            children = (getattr(x, f.name) for f in fields(x))
        case tuple():
            children = iter(x)
        case _:
            children = iter(())
    for child in children:
        yield from visit(child, cls)


@dataclass(frozen=True)
class Node:
    """Base of every program node."""

    @property
    def reads(self) -> set[SigId]:
        """Every signal referenced anywhere inside this node."""
        return {r.sig for r in self.visit(Ref)}

    def visit[T: Node](this, cls: type[T]) -> Iterator[T]:
        return visit(this, cls)

    @classmethod
    def set_child_budget(cls, field: str, child: Frame) -> None:
        """Adjusts a child's budget before it is drawn. By default it keeps this node's budget."""


@dataclass(frozen=True)
class Expr(Node):
    """Represents an arithmetic / boolean expression."""

    def width(self, ctx: Ctx) -> int:
        raise NotImplementedError


@dataclass(frozen=True)
class Block(Node):
    """Base of every control flow block."""

    @property
    def conditions(self) -> tuple[Expr, ...]:
        """Expressions that select which assigns run."""
        return ()

    @property
    def condition_reads(self) -> set[SigId]:
        return {s for c in self.conditions for s in c.reads}

    @property
    def targets(self) -> set[SigId]:
        """Every signal assigned anywhere inside this block."""
        return {a.target for a in self.visit(Assign)}


## Declarations


@dataclass(frozen=True)
class Decl(Node):
    kind: ClassVar[Kind]
    width: int
    signed: bool

    def into_sig(this, ctx: Ctx) -> Sig:
        return Sig(len(ctx.sigs), this.kind, this.width, this.signed)


@dataclass(frozen=True)
class Input(Decl):
    kind: ClassVar[Kind] = "input"


@dataclass(frozen=True)
class Output(Decl):
    kind: ClassVar[Kind] = "output"


@dataclass(frozen=True)
class Wire(Decl):
    kind: ClassVar[Kind] = "wire"


@dataclass(frozen=True)
class Reg(Decl):
    kind: ClassVar[Kind] = "reg"
    init: int


@dataclass(frozen=True)
class Declarations(Node):
    inputs: tuple[Input, ...]
    outputs: tuple[Output, ...]
    wires: tuple[Wire, ...]
    regs: tuple[Reg, ...]

    @property
    def all(self) -> tuple[Decl, ...]:
        return (*self.inputs, *self.outputs, *self.wires, *self.regs)


## Statements


@dataclass(frozen=True)
class Assign(Node):
    target: SigId
    expr: Expr


@dataclass(frozen=True)
class Case(Node):
    cond: Expr
    body: tuple[Assign, ...]


@dataclass(frozen=True)
class Arm(Node):
    value: int
    body: tuple[Assign, ...]


@dataclass(frozen=True)
class Always(Block):
    body: tuple[Assign, ...]


@dataclass(frozen=True)
class If(Block):
    cases: tuple[Case, ...]  # elif chain
    default: tuple[Assign, ...]  # else body

    @property
    def conditions(self) -> tuple[Expr, ...]:
        return tuple(c.cond for c in self.cases)


@dataclass(frozen=True)
class Switch(Block):
    subject: Expr
    arms: tuple[Arm, ...]
    default: tuple[Assign, ...]

    @property
    def conditions(self) -> tuple[Expr, ...]:
        return (self.subject,)


@dataclass(frozen=True)
class Program(Node):
    decls: Declarations
    blocks: tuple[Block, ...]


## Expressions


@dataclass(frozen=True)
class Const(Expr):
    value: int

    def width(self, ctx: Ctx) -> int:
        return max(1, self.value.bit_length())


@dataclass(frozen=True)
class Ref(Expr):
    sig: SigId

    def width(self, ctx: Ctx) -> int:
        return ctx.sigs[self.sig].width


@dataclass(frozen=True)
class Unop(Expr):
    op: str
    a: Expr

    def width(self, ctx: Ctx) -> int:
        return 1 if self.op == "bool" else self.a.width(ctx)


@dataclass(frozen=True)
class Binop(Expr):
    op: str
    a: Expr
    b: Expr

    def width(self, ctx: Ctx) -> int:
        return max(self.a.width(ctx), self.b.width(ctx))


@dataclass(frozen=True)
class Cmp(Expr):
    op: str
    a: Expr
    b: Expr

    def width(self, ctx: Ctx) -> int:
        return 1

    @classmethod
    def set_child_budget(cls, field: str, child: Frame) -> None:
        child.budget = MAX_WIDTH  # the result is 1 bit, whatever the operands are


@dataclass(frozen=True)
class Reduce(Expr):
    op: str
    a: Expr

    def width(self, ctx: Ctx) -> int:
        return 1

    @classmethod
    def set_child_budget(cls, field: str, child: Frame) -> None:
        child.budget = MAX_WIDTH  # the result is 1 bit, whatever the operand is


@dataclass(frozen=True)
class Mux(Expr):
    sel: Expr
    a: Expr
    b: Expr

    def width(self, ctx: Ctx) -> int:
        return max(self.a.width(ctx), self.b.width(ctx))

    @classmethod
    def set_child_budget(cls, field: str, child: Frame) -> None:
        if field == "sel":
            child.budget = MAX_WIDTH  # sel only needs to be nonzero


@dataclass(frozen=True)
class Shift(Expr):
    op: str
    a: Expr
    amount: int

    def width(self, ctx: Ctx) -> int:
        grow = self.amount if self.op == "shl" else 0
        return self.a.width(ctx) + grow


@dataclass(frozen=True)
class Bit(Expr):
    a: Expr
    index: int  # in [0, a.width)

    def width(self, ctx: Ctx) -> int:
        return 1

    @classmethod
    def set_child_budget(cls, field: str, child: Frame) -> None:
        child.budget = MAX_WIDTH  # the result is 1 bit, whatever the operand is


@dataclass(frozen=True)
class Slice(Expr):
    a: Expr
    offset: int  # in [0, a.width)
    length: int  # in [1, a.width - offset]

    def width(self, ctx: Ctx) -> int:
        return self.length

    @classmethod
    def set_child_budget(cls, field: str, child: Frame) -> None:
        if field == "a":
            child.budget = MAX_WIDTH  # the operand is sliced down to length


@dataclass(frozen=True)
class Rotate(Expr):
    dir: str
    a: Expr
    amount: int  # in [0, a.width)

    def width(self, ctx: Ctx) -> int:
        return self.a.width(ctx)


@dataclass(frozen=True)
class Flip(Expr):
    a: Expr

    def width(self, ctx: Ctx) -> int:
        return self.a.width(ctx)


@dataclass(frozen=True)
class Cat(Expr):
    parts: tuple[Expr, ...]

    def width(self, ctx: Ctx) -> int:
        return sum(p.width(ctx) for p in self.parts)


@dataclass(frozen=True)
class Repeat(Expr):
    a: Expr
    count: int

    def width(self, ctx: Ctx) -> int:
        return self.count * self.a.width(ctx)


###########
# Generator state
###########

type Leaf = int | bool | str
type Value = Node | tuple[Value, ...] | Leaf


@dataclass(frozen=True)
class Sig:
    id: SigId
    kind: Kind
    width: int
    signed: bool


# TODO: targets, pool, sigs, and readers are not names I'm super happy with
# more generally, I'm not happy with how Scope & Ctx are named
@dataclass(frozen=True)
class Scope:
    targets: tuple[Sig, ...] = ()  # signals the current block may assign
    pool: tuple[Sig, ...] = ()  # signals the current block may read without a comb loop


@dataclass
class Frame:
    """A symbol being expanded. Children are appended as they are drawn."""

    symbol: Symbol | ListOf
    parent: Frame | None = None
    own_scope: Scope | None = None
    budget: int = MAX_WIDTH  # widest expression this frame may produce
    children: list[Value] = field(default_factory=list)
    depth: int = field(init=False)

    def __post_init__(self) -> None:
        # Lists don't add depth, so the list of conditions in an in cost the same as the else
        step = 0 if isinstance(self.symbol, ListOf) else 1
        self.depth = self.parent.depth + step if self.parent else 0

    @property
    def scope(self) -> Scope:
        """Nearest scope set by an enclosing block."""
        if self.own_scope is not None:
            return self.own_scope
        return self.parent.scope if self.parent else Scope()

    # Since the caller is a frame, it is not yet a value
    # but because it is being called, all of the immediate left siblings must have finished
    # So the parents children are exclusively the siblings to the left
    @property
    def left_siblings(self) -> list[Value]:
        if self.parent is None:
            return []
        return self.parent.children

    def ancestor(self, symbol: Symbol) -> Frame:
        """Nearest enclosing frame for symbol."""
        assert self.parent is not None, f"no enclosing {symbol!r}"
        return self.parent if self.parent.symbol == symbol else self.parent.ancestor(symbol)

    def readable(self) -> tuple[Sig, ...]:
        """Signals this frame may read: no comb loop, and narrow enough to fit."""
        return tuple(s for s in self.scope.pool if s.width <= self.budget)


@dataclass
class Ctx:
    """Whole-program state, one per generated program: declared signals and
    the comb read graph so far."""

    sigs: list[Sig] = field(default_factory=list)
    readers: dict[SigId, set[SigId]] = field(default_factory=dict)

    @property
    def targets(self) -> list[Sig]:
        return [s for s in self.sigs if s.kind != "input"]

    def descendants(self, roots: Iterable[SigId]) -> set[SigId]:
        seen: set[SigId] = set()
        stack = list(roots)
        while stack:
            s = stack.pop()
            if s not in seen:
                seen.add(s)
                stack.extend(self.readers.get(s, ()))
        return seen

    def is_comb(self, sig: SigId) -> bool:
        return self.sigs[sig].kind != "reg"

    def connect(self, reads: Iterable[SigId], targets: Iterable[SigId]) -> None:
        comb = {t for t in targets if self.is_comb(t)}
        for r in reads:
            self.readers.setdefault(r, set()).update(comb)

    def pool(self, targets: Iterable[Sig]) -> tuple[Sig, ...]:
        descend = self.descendants(t.id for t in targets if self.is_comb(t.id))
        # return all signals where the id is not already blocked by a descendant
        return tuple(s for s in self.sigs if s.id not in descend)


###########
# Grammar callbacks
###########


@dataclass(frozen=True)
class ListOf:
    item: Symbol
    min_size: int = 0
    max_size: int = 4
    shared: bool = False  # items share one budget, each gets what the earlier ones left, like Cat parts

    def __post_init__(self) -> None:
        assert not self.shared or self.min_size <= 1, "a shared budget can run out after the first item"


class Alt:
    cls: type[Node]
    symbols: dict[str, Symbol | ListOf]

    def __init__(self, cls: type[Node], **symbols: Symbol | ListOf):
        names = [f.name for f in fields(cls)]
        assert list(symbols) == names, f"{cls.__name__} fields are {names}, got {list(symbols)}"
        self.cls = cls
        self.symbols = symbols

    @property
    def is_leaf(self) -> bool:
        return all(isinstance(s, str) and s.isupper() for s in self.symbols.values())

    def build(self, children: list[Value]) -> Node:
        return self.cls(*children)


# TODO: clean up how this is handled, make it handled automatically when traversing grammar
# TODO: can probably get rid of this? or keep it for the sake of maybe something else will need to be global
@dataclass(frozen=True)
class Env:
    # TODO: rename this into connectivity?
    ctx: Ctx  # global: whole-program state, shared and mutable


class Hook(Protocol):
    """A leaf whose domain depends on context."""

    def __call__(self, draw: DrawFn, frame: Frame, env: Env, /) -> Leaf: ...


class Guard(Protocol):
    """Whether an alternative may be chosen in this context."""

    def __call__(self, draw: DrawFn, frame: Frame, env: Env, /) -> bool: ...


class Pre(Protocol):
    """Runs when a rule starts, before its children. Only effect is mutation."""

    def __call__(self, draw: DrawFn, frame: Frame, env: Env, /) -> None: ...


class Post(Protocol):
    """Runs once a rule's node is complete. Only effect is mutation."""

    def __call__(self, draw: DrawFn, node: Node, env: Env, /) -> None: ...
