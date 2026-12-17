from collections.abc import Callable
import shutil
from pathlib import Path

from pyosys import libyosys as ys
from ir.base import IrContainer
from ir.parsing import parse_document, parse_raw_sexpr

__file_dir__ = Path(__file__).absolute().parent

files = [
    "checked.sv",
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

        properties: list[ys.Cell] = []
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
                        checker_type = "contains"
                    case "\\gold_pir_not_contains":
                        checker = check_not_contains
                        checker_type = "not contains"
                    case "\\gold_pir_signals":
                        checker = check_signals
                        checker_type = "signals"
                    case "\\gold_pir_defs":
                        checker = check_defs
                        checker_type = "defs"
                    case other:
                        assert not other.startswith("\\gold_pir"), f"unknown attribute {attr} for {cell.name}"
                        continue

                gate_pir = load_gate_pir(cell, mod_dir)
                gold_pir = cell.get_string_attribute(attr)

                print(f" cell {cell.name} {cell.type} ({checker_type})")
                matches, err_str = checker(gate_pir, gold_pir)
                if matches:
                    print("  Passed!")
                    properties.append(cell)
                else:
                    print("  " + err_str)
                    exit(1)

        assert len(properties) == count, f"got {len(properties)} expected {count}"
        print(f" All {count} properties passed!")

        shutil.rmtree(mod_dir)
