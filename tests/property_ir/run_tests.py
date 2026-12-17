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

def check_full(cell: ys.Cell, mod_dir: Path) -> bool:
    # extract expected (gold) property
    gold_pir = cell.get_string_attribute("\\gold_pir")
    if not gold_pir:
        return False

    print(f" cell {cell.name} {cell.type} (full)")

    # construct gold IR
    gold_document = parse_raw_sexpr(gold_pir)
    gold_container = IrContainer()
    parse_document(gold_document, gold_container)

    # load dumped gate
    gate_pir = load_gate_pir(cell, mod_dir)

    # construct gate IR
    gate_document = parse_raw_sexpr(gate_pir)
    gate_container = IrContainer()
    parse_document(gate_document, gate_container)

    # compare gate & gold
    assert gate_container == gold_container, f"{gate_pir} != {gold_pir}"
    return True

def check_contains(cell: ys.Cell, mod_dir: Path) -> bool:
    # extract expected (gold) property
    gold_pir = cell.get_string_attribute("\\gold_pir_contains")
    if not gold_pir:
        return False

    print(f" cell {cell.name} {cell.type} (contains)")

    # load dumped gate
    gate_pir = load_gate_pir(cell, mod_dir)

    # check gold appears in gate
    assert gold_pir in gate_pir, f"{gate_pir} does not contain {gold_pir}"
    return True

def check_not_contains(cell: ys.Cell, mod_dir: Path) -> bool:
    # extract expected (gold) property
    gold_pir = cell.get_string_attribute("\\gold_pir_not_contains")
    if not gold_pir:
        return False

    print(f" cell {cell.name} {cell.type} (not contains)")

    # load dumped gate
    gate_pir = load_gate_pir(cell, mod_dir)

    # check gold does not appear in gate
    assert gold_pir not in gate_pir, f"{gate_pir} should not contain {gold_pir}"
    return True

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
            if (check_full(cell, mod_dir)
                or check_contains(cell, mod_dir)
                or check_not_contains(cell, mod_dir)
            ):
                print("  Passed!")
                properties.append(cell)

        assert len(properties) == count, f"got {len(properties)} expected {count}"
        print(f" All {count} properties passed!")

        shutil.rmtree(mod_dir)
