from pyosys import libyosys as ys

d = ys.Design()
m = d.addModule("\\top")
a = m.addWire("\\a", 4)
b = m.addWire("\\b", 4)
y = m.addWire("\\y", 4)

assert a.attributes.get_src() == ys.SrcRef.Null
assert ys.SrcRef() == ys.SrcRef.Null

try:
	hash(a.attributes.get_src())
	assert False, "expected TypeError"
except TypeError:
	pass

srcs = d.src_pool()
first = srcs.add_parsed("top.v:1.2-1.3")
second = srcs.add_parsed("top.v:2.2-2.3")
assert first != ys.SrcRef.Null
assert srcs.add_parsed("top.v:1.2-1.3") == first
assert srcs.str(first) == "top.v:1.2-1.3"

a.attributes.set_src(first)
assert a.attributes.get_src() == first
assert a.src_pool().str(a.attributes.get_src()) == "top.v:1.2-1.3"

b.attributes.set_src(a.attributes.get_src())
assert b.attributes.get_src() == first

both = srcs.merge(first, second)
assert set(srcs.locations(both)) == {"top.v:1.2-1.3", "top.v:2.2-2.3"}
assert srcs.merge(both, first) == both

c = m.addAnd("\\and", ys.SigSpec(a), ys.SigSpec(b), ys.SigSpec(y), src=both)
assert c.attributes.get_src() == both
assert c.src_pool().str(c.attributes.get_src()) == srcs.str(both)
assert m.addOr("\\or", ys.SigSpec(a), ys.SigSpec(b), ys.SigSpec(y)).attributes.get_src() == ys.SrcRef.Null
