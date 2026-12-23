from collections.abc import Callable
import shutil
from pathlib import Path

from pyosys import libyosys as ys
from ir.base import (
    IrContainer,
    PropertyDirective,
    NodeId,
    RawSExpr,
    LiteralType,
)
from ir.parsing import (
    parse_document,
    parse_raw_sexpr,
    parse_expression,
)

__file_dir__ = Path(__file__).absolute().parent

files = [
    "checked.sv",
    "basic.sv",
]

def load_gate_pir(cell: ys.Cell, mod_dir: Path) -> str:
    cell_file = cell.name.str().lstrip('\\')
    cell_file += "_property.pir"
    cell_path = Path(mod_dir) / cell_file
    gate_pir: str
    with open(cell_path, "r") as f:
        gate_pir = f.read()

    return gate_pir

def parse_document_from_sexpr(pir: str) -> IrContainer:
    document = parse_raw_sexpr(pir)
    ir_container = IrContainer()
    parse_document(document, ir_container)
    return ir_container

def check_full(gate_pir: str, gold_pir: str) -> tuple[bool, str]:
    """full IR document comparison"""
    gold_container = parse_document_from_sexpr(gold_pir)
    gate_container = parse_document_from_sexpr(gate_pir)
    return gate_container == gold_container, f"{gate_pir} != {gold_pir}"

def check_contains(gate_pir: str, gold_pir: str) -> tuple[bool, str]:
    """raw text comparison that gold is included in gate"""
    return gold_pir in gate_pir, f"{gate_pir} does not contain {gold_pir}"

def check_not_contains(gate_pir: str, gold_pir: str) -> tuple[bool, str]:
    """raw text comparison that gold is not included in gate"""
    return gold_pir not in gate_pir, f"{gate_pir} should not contain {gold_pir}"

def check_signals(gate_pir: str, gold_pir: str) -> tuple[bool, str]:
    """parsed IR document checking named signals (inputs)"""
    gate_container = parse_document_from_sexpr(gate_pir)
    gate_signals = gate_container.source_nodes.keys()
    gold_signals = set(gold_pir.split(','))
    return gate_signals == gold_signals, f"{gate_signals} != {gold_signals}"

def check_defs(gate_pir: str, gold_pir: str) -> tuple[bool, str]:
    """parsed IR document checking named declarations"""
    gate_container = parse_document_from_sexpr(gate_pir)
    gate_signals = gate_container.inner_nodes.keys()
    gold_signals = set(gold_pir.split(','))
    return gate_signals == gold_signals, f"{gate_signals} != {gold_signals}"

def get_directive(container: IrContainer) -> PropertyDirective:
    if len(container.directives) != 1:
        raise NotImplementedError("Unable to compare multiple directives")

    directive = container.directives[0]
    if not isinstance(directive, PropertyDirective):
        raise NotImplementedError(f"{type(directive)} != PropertyDirective")

    return directive

def check_directive(gate_pir: str, gold_pir: str) -> tuple[bool, str]:
    container = parse_document_from_sexpr(gate_pir)
    directive = get_directive(container)

    gate = directive.op_symbol()
    return gate == gold_pir, f"{gate} != {gold_pir}"

def check_scope(gate_pir: str, gold_pir: str) -> tuple[bool, str]:
    container = parse_document_from_sexpr(gate_pir)
    directive = get_directive(container)

    gate = directive.evaluation_scope.value
    return gate == gold_pir, f"{gate} != {gold_pir}"

def check_node_equivalence(gate: NodeId, gold: NodeId, container: IrContainer) -> bool:
    if gate == gold:
        return True

    gate_node = container[gate]
    gold_node = container[gold]

    if gate_node.node_type() != gold_node.node_type():
        return False

    for field in gate_node.node_type().get_child_fields():
        gate_elem = getattr(gate_node, field.name)
        gold_elem = getattr(gold_node, field.name)
        if not check_elem_equivalence(gate_elem, gold_elem, container):
            return False

    return True

def check_elem_equivalence[T: (list[NodeId], NodeId, LiteralType)](gate_elem: T, gold_elem: T, container: IrContainer) -> bool:
    if isinstance(gate_elem, list) and isinstance(gold_elem, list):
        try:
            for gate_child, gold_child in zip(gate_elem, gold_elem, strict=True):
                if not check_node_equivalence(gate_child, gold_child, container):
                    return False
        except ValueError:
            return False
        else:
            return True
    elif isinstance(gate_elem, NodeId) and isinstance(gold_elem, NodeId):
        return check_node_equivalence(gate_elem, gold_elem, container)
    else:
        return gate_elem == gold_elem

def check_wrapped_equivalence(gate: NodeId | None, gold_pir: str, container: IrContainer) -> bool:
    match (gate, gold_pir):
        case None, "":
            return True
        case None, _:
            return False
        case _, "":
            return False

    if gold_pir.startswith("("):
        gold_expr = parse_raw_sexpr(gold_pir)
    else:
        gold_expr = gold_pir
    gold = parse_expression(gold_expr, None, container.global_nodes, container)
    return check_node_equivalence(gate, gold, container)

def check_enable(gate_pir: str, gold_pir: str) -> tuple[bool, str]:
    container = parse_document_from_sexpr(gate_pir)
    directive = get_directive(container)

    enable = directive.enable
    expected_str = f"':enable {gold_pir}'" if gold_pir else "empty enable"
    return check_wrapped_equivalence(enable, gold_pir, container), f"Expected {expected_str}, got {gate_pir}"

def check_disable(gate_pir: str, gold_pir: str) -> tuple[bool, str]:
    container = parse_document_from_sexpr(gate_pir)
    directive = get_directive(container)

    disable = directive.disable_iff
    expected_str = f"':disable_iff {gold_pir}'" if gold_pir else "empty disable"
    return check_wrapped_equivalence(disable, gold_pir, container), f"Expected {expected_str}, got {gate_pir}"

def nested_sexpr_contains(gate: RawSExpr, gold: RawSExpr) -> bool:
    if not isinstance(gate, list):
        return gate == gold
    for node in gate:
        if nested_sexpr_contains(node, gold):
            return True
    return False

def check_contains_sexpr(gate_pir: str, gold_pir: str) -> tuple[bool, str]:
    document = parse_raw_sexpr(gate_pir)
    return nested_sexpr_contains(document, gold_pir), f"{gold_pir} not in {document}"

def check_contains_node(gate_pir: str, gold_pir: str) -> tuple[bool, str]:
    container = parse_document_from_sexpr(gate_pir)
    stop_before = container.next_raw_node_id

    gold_expr = parse_raw_sexpr(gold_pir)
    gold = parse_expression(gold_expr, None, container.source_nodes, container)

    result = False
    for node in container.nodes.keys():
        if node.raw >= stop_before:
            break
        if check_node_equivalence(node, gold, container):
            result = True
            break

    return result, f"{gold_pir} not in {gate_pir}"

# check each file
for file in files:
    d = ys.Design()

    ys.run_pass(f"verific -sv {__file_dir__ / file}", d)
    ys.run_pass(f"verific -import -sva-continue-on-err -all", d)

    # TODO drop this when we aren't generating both properties
    ys.run_pass(f"select t:$property %co2", d)

    # check each module with a 'gold_pir_count' attribute
    for mod in d.selected_modules():
        try:
            count_attr = mod.attributes["\\gold_pir_count"]
        except KeyError:
            continue
        else:
            count = count_attr.as_int()

        mod_dir = Path("tmp") / mod.name.str().lstrip('\\')

        # dump evaluated (gate) properties
        ys.run_pass(f"property_ir -dump {mod_dir} {mod.name}", d)

        print(f"mod {mod.name} ({count})")

        found = 0
        for cell in mod.selected_cells():
            for attr in cell.attributes:
                checker: Callable[[str, str], tuple[bool, str]] | None = None
                checker_type = ""
                match str(attr):
                    case "\\gold_pir":
                        checker = check_full
                        checker_type = "full"
                    case "\\gold_pir_contains":
                        checker = check_contains
                    case "\\gold_pir_not_contains":
                        checker = check_not_contains
                    case "\\gold_pir_signals":
                        checker = check_signals
                    case "\\gold_pir_defs":
                        checker = check_defs
                    case "\\gold_pir_directive":
                        checker = check_directive
                    case "\\gold_pir_scope":
                        checker = check_scope
                    case "\\gold_pir_enable":
                        checker = check_enable
                    case "\\gold_pir_disable":
                        checker = check_disable
                    case "\\gold_pir_contains_sexpr":
                        checker = check_contains_sexpr
                    case "\\gold_pir_contains_node":
                        checker = check_contains_node
                    case other:
                        assert not other.startswith("\\gold_pir"), f"unknown attribute {attr} for {cell.name}"
                        continue

                if not checker_type:
                    attr_parts = str(attr).split('_', 2)
                    if attr_parts[0:2] == ["\\gold", "pir"]:
                        checker_type = attr_parts[2].replace('_', ' ')

                gate_pir = load_gate_pir(cell, mod_dir)
                gold_pirs = cell.get_string_attribute(attr)

                print(f" cell {cell.name} {cell.type} ({checker_type})")
                for gold_pir in gold_pirs.split(';'):
                    invert = gold_pir.startswith("~")
                    if invert:
                        gold_pir = gold_pir[1:]
                    matches, err_str = checker(gate_pir, gold_pir)
                    if invert != matches:
                        print("  Passed!")
                        found += 1
                        continue
                    elif matches:
                        print("  Expected failure!")
                    else:
                        print("  Failed!")
                    print("  " + err_str)
                    exit(1)

        assert found == count, f"got {found} expected {count}"
        print(f" All {count} properties passed!")

        shutil.rmtree(mod_dir)
