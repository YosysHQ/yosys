from pprint import pprint

from amaranth.back import rtlil

from yst_dsl.grammar import programs
from yst_dsl.lower import Top

if __name__ == "__main__":
    program = programs().example()
    pprint(program, width=120)
    print()
    print(rtlil.convert(Top(program)))
