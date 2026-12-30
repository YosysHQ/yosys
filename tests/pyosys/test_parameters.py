from pyosys import libyosys as ys

d = ys.Design()
c = d.addModule("\\top").addCell("\\u_child", "\\child")
c.setParam("\\WIDTH", ys.Const(7, 8))
assert c.parameters["\\WIDTH"].as_int() == 7
assert "\\WIDTH" in c.parameters and len(c.parameters) == 1
del c.parameters["\\WIDTH"]
assert not c.hasParam("\\WIDTH")
