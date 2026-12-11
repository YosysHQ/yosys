#include "netviewHelpers.h"

#include <algorithm>
#include <sstream>

YOSYS_NAMESPACE_BEGIN

// Instance at a path of local names, or null
static const Netlist::Instance *at(const NetView &view, const std::string &path)
{
	const Netlist::Instance *inst = view.top();
	std::stringstream parts(path);
	std::string name;
	while (inst != nullptr && std::getline(parts, name, '/')) {
		const Netlist::Instance *next = nullptr;
		for (const Netlist::Instance *child : inst->children)
			if (child->name == name)
				next = child;
		inst = next;
	}
	return inst;
}

static TrackedRef instRef(const TrackedView &t, const std::string &path)
{
	return TrackedRef{.kind = TrackedRef::Kind::Instance, .instances = {at(*t.view, path)}};
}

static std::string freshWireName()
{
	static int counter = 0;
	return stringf("\\idp_w%d", counter++);
}

// Instance with inputs on the signal, each output on a new wire
static Cell *addInstance(Module *parent, const char *name, Module *type, const SigSpec &input)
{
	Cell *cell = parent->addCell(name, type->name);
	for (IdString port : type->ports) {
		Wire *port_wire = type->wire(port);
		if (port_wire->port_input)
			cell->setPort(port, input);
		else
			cell->setPort(port, parent->addWire(freshWireName(), port_wire->width));
	}
	return cell;
}

static void removeCell(Module *module, const char *name)
{
	Cell *cell = module->cell(name);
	ASSERT_NE(cell, nullptr) << name;
	module->remove(cell);
}

// Ref is gone, not on the instance at the path
static void expectGoneNotAt(const TrackedView &t, const TrackedRef &ref, const std::string &path)
{
	const Netlist::Instance *impostor = at(*t.view, path);
	ASSERT_NE(impostor, nullptr) << path;
	EXPECT_TRUE(ref.gone);
	EXPECT_EQ(std::count(ref.instances.begin(), ref.instances.end(), impostor), 0);
}

// Ref is only the instance at the path
static void expectHit(const TrackedView &t, const TrackedRef &ref, const std::string &path)
{
	const Netlist::Instance *wanted = at(*t.view, path);
	ASSERT_NE(wanted, nullptr) << path;
	EXPECT_FALSE(ref.gone);
	EXPECT_EQ(ref.instances, std::vector<const Netlist::Instance *>{wanted});
}

// M has leaves x and y. top has u1, u2 and a private $p of M
class IdPathTest : public ::testing::Test
{
      protected:
	Design *d;
	Module *top, *m;
	Wire *in;

	void SetUp() override
	{
		ensurePasses();
		d = new Design;
		Module *inv = addInv(d, "\\INV");
		m = d->addModule("\\M");
		Wire *a = m->addWire("\\a");
		a->port_input = true;
		m->addWire("\\ox")->port_output = true;
		m->addWire("\\oy")->port_output = true;
		m->fixup_ports();
		addInstance(m, "\\x", inv, a)->setPort(ID(Y), m->wire("\\ox"));
		addInstance(m, "\\y", inv, a)->setPort(ID(Y), m->wire("\\oy"));
		top = d->addModule(ID(top));
		top->set_bool_attribute(ID::top);
		in = top->addWire("\\in");
		in->port_input = true;
		top->fixup_ports();
		addInstance(top, "\\u1", m, in);
		addInstance(top, "\\u2", m, in);
		addInstance(top, "$p", m, in);
	}

	void TearDown() override { delete d; }
};

// New instance has no id, so it is not the ref
TEST_F(IdPathTest, deletedInstanceIsGoneNotTheNewOne)
{
	TrackedView t(d);
	TrackedRef ref = instRef(t, "u1/x");
	t.checkpoint({&ref});
	removeCell(top, "\\u1");
	addInstance(top, "\\n", m, in);
	t.next({&ref});
	expectGoneNotAt(t, ref, "n/x");
}

// As above, flatten $scopeinfo of the new one has no id
TEST_F(IdPathTest, deletedInstanceIsGoneNotTheFlattenedNewOne)
{
	TrackedView t(d);
	TrackedRef ref = instRef(t, "u1/x");
	t.checkpoint({&ref});
	removeCell(top, "\\u1");
	addInstance(top, "\\n", m, in);
	Pass::call(d, "flatten top/n");
	t.next({&ref});
	expectGoneNotAt(t, ref, "n.x");
}

// Copy without its $scopeinfo is lost, not the twin t
TEST_F(IdPathTest, flattenCopyWithoutItsScopeinfoIsGone)
{
	TrackedView t(d);
	TrackedRef ref = instRef(t, "u1/x");
	t.checkpoint({&ref});
	Cell *twin = addInstance(top, "\\t", d->module("\\INV"), in);
	twin->attributes = m->cell("\\x")->attributes;
	t.next({&ref});
	TrackedRef twin_ref = instRef(t, "t");
	t.checkpoint({&ref, &twin_ref});
	Pass::call(d, "flatten top/u1");
	removeCell(top, "\\u1");
	t.next({&ref, &twin_ref});
	expectGoneNotAt(t, ref, "u1.x");
	expectHit(t, twin_ref, "t");
}

// New instance with the old name has no id
TEST_F(IdPathTest, deletedInstanceIsGoneNotTheNewOneWithItsName)
{
	TrackedView t(d);
	TrackedRef ref = instRef(t, "u1/x");
	t.checkpoint({&ref});
	removeCell(top, "\\u1");
	addInstance(top, "\\u1", m, in);
	t.next({&ref});
	expectGoneNotAt(t, ref, "u1/x");
}

// New instance takes a flattened scope name, ref on u2 stays
TEST_F(IdPathTest, deletedFlattenCopyIsGoneNotTheNewScopeWithItsName)
{
	TrackedView t(d);
	TrackedRef ref1 = instRef(t, "u1/x");
	TrackedRef ref2 = instRef(t, "u2/x");
	t.checkpoint({&ref1, &ref2});
	Pass::call(d, "flatten top/u1");
	removeCell(top, "\\u1.x");
	removeCell(top, "\\u1.y");
	removeCell(top, "\\u1"); // The $scopeinfo
	addInstance(top, "\\u1", m, in);
	t.next({&ref1, &ref2});
	expectGoneNotAt(t, ref1, "u1/x");
	expectHit(t, ref2, "u2/x");
}

// Copy u1.g.x keeps the ref path, scope g adds no level
TEST_F(IdPathTest, submodThenFlattenFindsTheRef)
{
	TrackedView t(d);
	TrackedRef ref = instRef(t, "u1/x");
	t.checkpoint({&ref});
	Pass::call(d, "submod -name g M/x");
	Pass::call(d, "flatten top/u1");
	t.next({&ref});
	expectHit(t, ref, "u1.g.x");
}

// x below new instance c is a copy, x stays the ref
TEST_F(IdPathTest, copyBelowANewScopeIsNotTheRef)
{
	TrackedView t(d);
	TrackedRef ref = instRef(t, "u1/x");
	t.checkpoint({&ref});
	Module *m_copy = m->clone();
	m_copy->name = d->twines().add("\\M2");
	d->add(m_copy);
	addInstance(m, "\\c", m_copy, m->wire("\\a"));
	t.next({&ref});
	expectHit(t, ref, "u1/x");
}

// techmap adds no hdlname level, so u2 copies are not the ref
TEST_F(IdPathTest, deletedInstanceIsGoneNotATechmapCopyOfASibling)
{
	TrackedView t(d);
	TrackedRef ref = instRef(t, "u1/x");
	t.checkpoint({&ref});
	Pass::call(d, "design -save idpathG");
	removeCell(top, "\\u1");
	removeCell(top, "$p");
	Pass::call(d, "techmap -map %idpathG top/u2");
	t.next({&ref});
	expectGoneNotAt(t, ref, "u2.x");
}

YOSYS_NAMESPACE_END
