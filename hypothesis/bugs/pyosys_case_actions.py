from pyosys import libyosys as ys

design = ys.Design()
module = design.addModule("\\top")
wire = ys.SigSpec(module.addWire("\\a", 1))
process = module.addProcess("\\p")
process.root_case.actions.append((wire, wire))
assert len(process.root_case.actions) == 1
