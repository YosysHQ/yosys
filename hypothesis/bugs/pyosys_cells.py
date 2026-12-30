from pyosys import libyosys as ys

design = ys.Design()
module = design.addModule("\\top")
list(module.cells())
