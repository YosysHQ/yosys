from pyosys import libyosys as ys


def fresh_wire():
	d = ys.Design()
	return d, d.addModule("\\top").addWire("\\data", 4)


def test_src_through_dict_key():
	d, w = fresh_wire()
	w.attributes["\\src"] = ys.Const("top.v:1.1-1.5")
	assert w.attributes.has_src()
	assert w.src_pool().str(w.attributes.get_src()) == "top.v:1.1-1.5"
	assert w.attributes["\\src"].decode_string() == "top.v:1.1-1.5"
	assert w.get_string_attribute("\\src") == "top.v:1.1-1.5"

	del w.attributes["\\src"]
	assert not w.attributes.has_src()
	assert "\\src" not in w.attributes


def test_missing_key_raises():
	d, w = fresh_wire()
	try:
		w.attributes["\\src"]
		assert False, "expected KeyError"
	except KeyError:
		pass
	try:
		del w.attributes["\\src"]
		assert False, "expected KeyError"
	except KeyError:
		pass


def test_dict_protocol_includes_src():
	d, w = fresh_wire()
	w.attributes["\\src"] = ys.Const("top.v:1.1-1.5")
	w.set_bool_attribute("\\keep")
	assert len(w.attributes) == 2
	assert {str(name) for name in w.attributes} == {"\\src", "\\keep"}
	assert {str(name): value.as_bool() for name, value in w.attributes.items()}["\\keep"]
	assert len(w.attributes.keys()) == len(w.attributes.values()) == 2
	assert w.attributes.get("\\missing") is None


def test_whole_assignment():
	d, w = fresh_wire()
	w.set_bool_attribute("\\keep")
	w.attributes = {"\\src": ys.Const("top.v:2.1-2.5"), "\\note": ys.Const("a|b")}
	assert w.src_pool().str(w.attributes.get_src()) == "top.v:2.1-2.5"
	assert not w.has_attribute("\\keep")
	assert set(w.get_strpool_attribute("\\note")) == {"a", "b"}

	w.attributes = {}
	assert not w.attributes.has_src() and len(w.attributes) == 0


def test_legacy_accessors():
	d, w = fresh_wire()
	w.set_bool_attribute("\\keep")
	assert w.get_bool_attribute("\\keep")
	assert not w.get_bool_attribute("\\missing")

	w.set_string_attribute("\\note", "x")
	w.set_string_attribute("\\note", "")
	assert not w.has_attribute("\\note")

	w.set_intvec_attribute("\\vec", [1, -2, 3])
	assert w.get_string_attribute("\\vec") == "1 -2 3"
	assert list(w.get_intvec_attribute("\\vec")) == [1, -2, 3]


def test_attributes_accessors():
	d, w = fresh_wire()
	w.attributes.set_bool("\\flag")
	assert w.attributes.get_bool("\\flag") and w.attributes.has("\\flag")
	w.attributes.set_bool("\\flag", False)
	assert not w.attributes.has("\\flag")

	w.attributes.set_string("\\note", "y")
	assert w.attributes.get_string("\\note") == "y"
	w.attributes.set_intvec("\\vec", [4, 5])
	assert list(w.attributes.get_intvec("\\vec")) == [4, 5]
	w.attributes.set_hdlname(["a", "b"])
	assert list(w.attributes.get_hdlname()) == ["a", "b"]

	w.attributes["\\src"] = ys.Const("top.v:3.1-3.5")
	assert w.attributes.has("\\src") and w.attributes.has_src()


test_src_through_dict_key()
test_missing_key_raises()
test_dict_protocol_includes_src()
test_whole_assignment()
test_legacy_accessors()
test_attributes_accessors()
