from collections.abc import Callable

from hypothesis import strategies as st
from hypothesis.strategies import DrawFn, SearchStrategy

from .ir import *

#######
# TODO:
#######
# - TODO: change LEAVES: dict[Symbol, SearchStrategy[Leaf]] to LEAVES: dict[Symbol, Domain]
#   - then picking from the domain can but isn't necessarilly done by hypothesis
#   - hopefully easier to test
#   - The only hiccup I forsee is that seperate draws may have custom logic in hypothesis, i.e. swarm testing? does merging draws affect anything negatively?
# - TODO: Get rid of 99% of the block comments
# - TODO: Better typing
#   - Hooks - see elsewhere
#   - Grammar via Alt
#       - either of these returns an optional value of the type being generated
# - TODO: Better propagation of the global max width along with sibling widths for exprs
# - TODO: keep an eye out for convientient APIs add
#   - like ctx.connect
#   - maybe wait until after renaming for env / scope
#   - probably nice to add APIs to Env - but tbd
# - TODO: Rename Env / Ctx / Scope to something more obvious
#   - blocked by general refactor
# - TODO: Check how are reg assignments handled currently, are they semantically valid

###########
# Grammar
###########

GRAMMAR: dict[Symbol, list[Alt]] = {
    "program": [
        Alt(Program, decls="decls", blocks=ListOf("block", min_size=1)),
    ],
    "decls": [
        Alt(
            Declarations,
            inputs=ListOf("input"),
            outputs=ListOf("output", min_size=1),
            wires=ListOf("wire"),
            regs=ListOf("reg"),
        ),
    ],
    "input": [Alt(Input, width="WIDTH", signed="SIGNED")],
    "output": [Alt(Output, width="WIDTH", signed="SIGNED")],
    "wire": [Alt(Wire, width="WIDTH", signed="SIGNED")],
    "reg": [Alt(Reg, width="WIDTH", signed="SIGNED", init="CONST")],
    ## Control Flow
    "block": [
        Alt(Always, body=ListOf("assign", min_size=1)),
        # TODO: Make else optional
        Alt(If, cases=ListOf("case", min_size=1), default=ListOf("assign")),
        Alt(Switch, subject="expr", arms=ListOf("arm", min_size=1), default=ListOf("assign")),
    ],
    "case": [
        Alt(Case, cond="expr", body=ListOf("assign", min_size=1)),
    ],
    "arm": [
        Alt(Arm, value="CONST", body=ListOf("assign", min_size=1)),
    ],
    ## Expressions
    "assign": [
        Alt(Assign, target="TARGET", expr="expr"),
    ],
    "expr": [
        Alt(Const, value="CONST"),
        Alt(Ref, sig="REF"),
        Alt(Unop, op="OP1", a="expr"),
        Alt(Binop, op="OP2", a="expr", b="expr"),
        Alt(Cmp, op="CMP", a="expr", b="expr"),
        Alt(Reduce, op="RED", a="expr"),
        # TODO: the first expr is type constrained by the size of expr, how can that be added
        # TOOD: A later consideration, but can / should types be added to the mutator
        Alt(Mux, sel="expr", a="expr", b="expr"),
        Alt(Shift, op="SHIFT", a="expr", amount="AMOUNT"),
        Alt(Bit, a="expr", index="INDEX"),
        Alt(Slice, a="expr", offset="INDEX", length="LENGTH"),
        Alt(Rotate, dir="DIR", a="expr", amount="INDEX"),
        Alt(Flip, a="expr"),
        Alt(Cat, parts=ListOf("expr", min_size=1, shared=True)),
        Alt(Repeat, a="expr", count="COUNT"),
    ],
}
LEAVES: dict[Symbol, SearchStrategy[Leaf]] = {
    "WIDTH": st.integers(1, MAX_WIDTH),
    "SIGNED": st.booleans(),
    "OP1": st.sampled_from(["invert", "neg", "bool"]),
    "OP2": st.sampled_from(["and", "or", "xor", "add", "sub"]),
    "CMP": st.sampled_from(["eq", "ne", "lt", "le", "gt", "ge"]),
    "RED": st.sampled_from(["any", "all", "xor"]),
    "SHIFT": st.sampled_from(["shl", "shr"]),
    "DIR": st.sampled_from(["left", "right"]),
}

###########
# Hooks
###########


def h_target(draw: DrawFn, frame: Frame, env: Env) -> SigId:
    return draw(st.sampled_from(frame.scope.targets)).id


def h_ref(draw: DrawFn, frame: Frame, env: Env) -> SigId:
    return draw(st.sampled_from(frame.readable())).id


# All int fields must be proceded directly by the wire which they refer to, this is how the ints are then drawn
def operand_width(frame: Frame, env: Env) -> int:
    """Width of the expression an index or length refers to: the Expr sibling built before it."""
    a = next(s for s in frame.left_siblings if isinstance(s, Expr))
    return a.width(env.ctx)


def h_index(draw: DrawFn, frame: Frame, env: Env) -> int:
    """A bit position inside the operand: Bit index, Slice offset, Rotate amount."""
    return draw(st.integers(0, operand_width(frame, env) - 1))


def h_length(draw: DrawFn, frame: Frame, env: Env) -> int:
    """Slice length: at least 1, must fit after the offset drawn just before it, and within the budget."""
    offset = frame.left_siblings[-1]
    assert isinstance(offset, int)
    return draw(st.integers(1, min(operand_width(frame, env) - offset, frame.budget)))


def h_count(draw: DrawFn, frame: Frame, env: Env) -> int:
    """Repeat count: at most 4, and every copy of the operand drawn before it must fit the budget."""
    return draw(st.integers(1, min(4, frame.budget // operand_width(frame, env))))


def h_amount(draw: DrawFn, frame: Frame, env: Env) -> int:
    """Shift amount: at most 15 (more than that started to have performance issues), and a left shift's growth must fit beside the operand drawn before it."""
    op = frame.left_siblings[0]
    room = frame.budget - operand_width(frame, env) if op == "shl" else 15
    return draw(st.integers(0, min(15, room)))


def h_const(draw: DrawFn, frame: Frame, env: Env) -> int:
    """A constant that fits where it goes: a reg init fits the reg, an arm value fits the switch subject."""
    assert frame.parent is not None
    match frame.parent.symbol:
        case "reg":
            width, signed = frame.left_siblings
            assert isinstance(width, int)
            half = 2 ** (width - 1)
            return draw(st.integers(-half, half - 1) if signed else st.integers(0, 2 * half - 1))
        case "arm":
            subject = frame.ancestor("block").children[0]
            assert isinstance(subject, Expr)
            return draw(st.integers(0, 2 ** subject.width(env.ctx) - 1))
        case _:
            return draw(st.integers(0, 2**frame.budget - 1))


HOOKS: dict[Symbol, Hook] = {
    "CONST": h_const,
    "TARGET": h_target,
    "REF": h_ref,
    "INDEX": h_index,
    "LENGTH": h_length,
    "COUNT": h_count,
    "AMOUNT": h_amount,
}

# Node class -> whether its alternative is allowed in this context
GUARDS: dict[type[Node], Guard] = {
    Ref: lambda draw, frame, env: bool(frame.readable()),
}

###########
# Pre: run when a rule starts, before its children
###########


def pick_targets(draw: DrawFn, frame: Frame, env: Env) -> None:
    """A block's targets, and the signals it may read without a comb loop."""
    ts = tuple(draw(st.lists(st.sampled_from(env.ctx.targets), min_size=1, max_size=3, unique=True)))
    frame.own_scope = Scope(ts, env.ctx.pool(ts))


PRE: dict[Symbol, Pre] = {
    "block": pick_targets,
}

###########
# Post: run once a rule's node is complete
###########


def declare(draw: DrawFn, node: Node, env: Env) -> None:
    assert isinstance(node, Decl)
    env.ctx.sigs.append(node.into_sig(env.ctx))


def commit_assign(draw: DrawFn, node: Node, env: Env) -> None:
    """An assign's refs feed its own target."""
    assert isinstance(node, Assign)
    env.ctx.connect(node.expr.reads, [node.target])


def commit_block(draw: DrawFn, node: Node, env: Env) -> None:
    """A block's conditions feed every target in the block."""
    assert isinstance(node, Block)
    env.ctx.connect(node.condition_reads, node.targets)


POST: dict[Symbol, Post] = {
    "input": declare,
    "output": declare,
    "wire": declare,
    "reg": declare,
    "assign": commit_assign,
    "block": commit_block,
}

###########
# Expander
###########


def make_expander(
    grammar: dict[Symbol, list[Alt]],
    leaves: dict[Symbol, SearchStrategy[Leaf]],
    hooks: dict[Symbol, Hook],
    guards: dict[type[Node], Guard],
    pre: dict[Symbol, Pre],
    post: dict[Symbol, Post],
    max_depth: int = 8,
) -> Callable[[], SearchStrategy[Program]]:
    def allowed(draw: DrawFn, alt: Alt, frame: Frame, env: Env) -> bool:
        guard = guards.get(alt.cls)
        return guard is None or guard(draw, frame, env)

    # TODO: needs cleaning
    @st.composite
    def sym(draw: DrawFn, frame: Frame, env: Env) -> Value:
        """Expands the frame's symbol. The parent made the frame and assigned its budget."""
        name = frame.symbol
        if isinstance(name, ListOf):
            return draw(sym_list(frame, env))

        # Preconditions
        is_uppercase = name.upper() == name
        is_lowercase = name.lower() == name

        # TODO: Add these asserts to a constructor of grammar
        # Then static types for leaves, hooks, grammar rules, and ListOf can all be typed more nicely
        # I think that would allow for a more organized way of expressing this
        assert is_uppercase or is_lowercase, (
            f"symbol {name!r} has mixed case: use UPPERCASE for leaves and hooks, lowercase for rules"
        )

        # Lexeme draw
        if name in hooks:
            return hooks[name](draw, frame, env)

        if name in leaves:
            return draw(leaves[name])

        assert is_lowercase, f"unknown leaf or hook {name!r}: add it to LEAVES or HOOKS"

        # Grammar Draw
        assert name in grammar, f"unknown rule {name!r}: add it to GRAMMAR"
        if name in pre:
            pre[name](draw, frame, env)

        alts = [a for a in grammar[name] if allowed(draw, a, frame, env)]
        if frame.depth >= max_depth:
            # Out of depth: stop recursing. Eventually a leaf rule will be hit
            alts = [a for a in alts if a.is_leaf] or alts
        alt = draw(st.sampled_from(alts))

        for field_name, s in alt.symbols.items():
            child = Frame(s, frame, budget=frame.budget)
            alt.cls.set_child_budget(field_name, child)
            frame.children.append(draw(sym(child, env)))

        node = alt.build(frame.children)
        assert not isinstance(node, Expr) or node.width(env.ctx) <= frame.budget, "budget broken"
        if name in post:
            post[name](draw, node, env)
        return node

    @st.composite
    def sym_list(draw: DrawFn, frame: Frame, env: Env) -> tuple[Value, ...]:
        lst = frame.symbol
        assert isinstance(lst, ListOf)
        size = draw(st.integers(lst.min_size, lst.max_size))
        for _ in range(size):
            budget = remaining(frame, env) if lst.shared else frame.budget
            if budget == 0:
                break
            frame.children.append(draw(sym(Frame(lst.item, frame, budget=budget), env)))
        return tuple(frame.children)

    def remaining(frame: Frame, env: Env) -> int:
        """What a shared budget has left after the items drawn so far."""
        return frame.budget - sum(c.width(env.ctx) for c in frame.children if isinstance(c, Expr))

    @st.composite
    def programs(draw: DrawFn) -> Program:
        node = draw(sym(Frame("program"), Env(Ctx())))
        assert isinstance(node, Program)
        return node

    return programs


programs = make_expander(GRAMMAR, LEAVES, HOOKS, GUARDS, PRE, POST)
