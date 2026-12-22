#include "netviewHelpers.h"

#include "kernel/sigtools.h"

YOSYS_NAMESPACE_BEGIN

using NetProtectTest = NetViewTest;

// the $barrier cells of a module
static std::vector<Cell *> barriersOf(Module *module)
{
	std::vector<Cell *> barriers;
	for (Cell *cell : module->cells()) {
		if (cell->type == ID($barrier))
			barriers.push_back(cell);
	}
	return barriers;
}

static void addAnd2(Module *module, const char *name, const SigSpec &a, const SigSpec &b, const SigSpec &y)
{
	Cell *gate = module->addCell(name, "\\AND2");
	gate->setPort(ID(A), a);
	gate->setPort(ID(B), b);
	gate->setPort(ID(Y), y);
}

static Cell *addBuffer(Module *module, const char *name, const SigSpec &a, const SigSpec &y)
{
	Cell *buffer = module->addCell(name, ID($_BUF_));
	buffer->setPort(ID::A, a);
	buffer->setPort(ID::Y, y);
	return buffer;
}

// u_inv0 becomes a new driver with a new buffer on the old wire
static std::pair<Cell *, Cell *> replaceWithBufferedDriver(Module *top, Cell *u_inv0)
{
	Wire *new_y = top->addWire("\\new_y");
	Cell *new_driver = top->addCell("\\new_driver", ID(INV));
	new_driver->setPort(ID(A), u_inv0->getPort(ID(A)));
	new_driver->setPort(ID(Y), new_y);
	Cell *buffer = addBuffer(top, "\\insbuf", new_y, u_inv0->getPort(ID(Y)));
	top->remove(u_inv0);
	return {new_driver, buffer};
}

static Cell *addBidiCell(Design *design, Module *parent, const SigSpec &signal)
{
	Module *bidi = design->addModule("\\BIDI");
	Wire *io = bidi->addWire("\\IO");
	io->port_input = true;
	io->port_output = true;
	bidi->fixup_ports();
	bidi->set_bool_attribute(ID::blackbox);
	Cell *b = parent->addCell("\\b", "\\BIDI");
	b->setPort("\\IO", signal);
	return b;
}

// the port drives a new wire, gives the signal it drove
static SigSpec detachPort(Cell *cell, IdString port, const char *wire_name)
{
	SigSpec old_signal = cell->getPort(port);
	cell->setPort(port, cell->module->addWire(wire_name));
	return old_signal;
}

// a blackbox TIEH with only an output Y
static void addTieHigh(Design *design)
{
	Module *tie_high = design->addModule("\\TIEH");
	tie_high->addWire(ID(Y))->port_output = true;
	tie_high->fixup_ports();
	tie_high->set_bool_attribute(ID::blackbox);
}

// a blackbox HA with input A and outputs Y and CO, CO on a new top output
static Cell *addHalfAdder(Design *design, Module *top, SigBit a)
{
	Module *half_adder = addInv(design, "\\HA");
	half_adder->addWire(ID(CO))->port_output = true;
	half_adder->fixup_ports();
	Wire *carry = top->addWire("\\carry");
	carry->port_output = true;
	top->fixup_ports();
	Cell *adder = top->addCell("\\adder", "\\HA");
	adder->setPort(ID(A), a);
	adder->setPort(ID(Y), top->addWire("\\sum"));
	adder->setPort(ID(CO), carry);
	return adder;
}

// Cell whose module joins its input to its output
static Cell *addFeedthrough(Design *design, Module *parent, const char *name, const SigSpec &from, const SigSpec &to)
{
	if (design->module(design->twines().find("\\ft")) == nullptr) {
		Module *ft = design->addModule("\\ft");
		Wire *ft_in = ft->addWire("\\i");
		ft_in->port_input = true;
		Wire *ft_out = ft->addWire("\\o");
		ft_out->port_output = true;
		ft->connect(ft_out, ft_in);
		ft->fixup_ports();
	}
	Cell *cell = parent->addCell(name, "\\ft");
	cell->setPort("\\i", from);
	cell->setPort("\\o", to);
	return cell;
}

// u_wrap holds inner, a feedthrough or a plain sub
static Cell *addWrap(Design *design, Module *top, const SigSpec &a, bool feedthrough)
{
	Module *wrap = design->addModule("\\wrap");
	Wire *wrap_a = wrap->addWire("\\a");
	wrap_a->port_input = true;
	wrap->fixup_ports();
	if (feedthrough)
		addFeedthrough(design, wrap, "\\inner", wrap_a, wrap->addWire("\\m"));
	else
		wrap->addCell("\\inner", "\\sub")->setPort("\\a", wrap_a);
	Cell *u_wrap = top->addCell("\\u_wrap", "\\wrap");
	u_wrap->setPort("\\a", a);
	return u_wrap;
}

// a dissolved inner leaves a $scopeinfo
static bool flattenKeepsInner(Design *design, TrackedView &t, TrackedRef ref)
{
	ref.keeps_reach = true;
	t.checkpoint({&ref});
	Pass::call(design, "flatten");
	Module *wrap = design->module(design->twines().find("\\wrap"));
	Cell *inner = wrap->cell(design->twines().find("\\inner"));
	return inner != nullptr && inner->type != ID($scopeinfo);
}

// the ref is the kept cell alone
static void expectKept(const TrackedRef &ref, const Netlist::Instance *kept, bool partial)
{
	EXPECT_FALSE(ref.gone);
	EXPECT_EQ(ref.partial, partial);
	EXPECT_EQ(ref.instances, std::vector<const Netlist::Instance *>{kept});
}

TEST_F(NetProtectTest, unprotectKeepsTheAnchors)
{
	TrackedView t(d);
	TrackedRef cell{.kind = TrackedRef::Kind::Instance, .instances = {t.child(u_inv2)}};
	TrackedRef pin = pinRef({t.child(u_inv2)->pins[0]});
	t.checkpoint({&cell, &pin});
	EXPECT_TRUE(u_inv2->get_bool_attribute(ID::keep));
	EXPECT_EQ(barriersOf(top).size(), 2u); // at the pin of the pin ref and at the output of the cell
	t.tracker.unprotect(d);
	EXPECT_FALSE(u_inv2->has_attribute(ID::keep));
	EXPECT_EQ(top->cells().size(), 3u);
	EXPECT_FALSE(t.view->upToDate());
	t.next({&cell, &pin});
	EXPECT_EQ(cell.instances, std::vector<const Netlist::Instance *>{t.child(u_inv2)});
}

TEST_F(NetProtectTest, cellThatBecameAWireGivesTheLoadsBehindIt)
{
	TrackedView t(d);
	TrackedRef cell{.kind = TrackedRef::Kind::Instance, .instances = {t.child(u_inv2)}};
	t.checkpoint({&cell});
	// a pass makes the cell a wire
	top->connect(u_inv2->getPort(ID(Y)), u_inv2->getPort(ID(A)));
	top->remove(u_inv2);
	t.next({&cell});
	EXPECT_TRUE(cell.instances.empty());
	EXPECT_TRUE(cell.pins.empty());
	EXPECT_FALSE(cell.partial);
	EXPECT_EQ(cell.loads, std::vector<const Netlist::Pin *>{t.view->top()->findPin("out", 0)});
	EXPECT_EQ(cell.port_cuts.size(), 2u);
}

// the view has no instance of an $input_port cell
TEST_F(NetProtectTest, loadsBehindPassAnInputPortCell)
{
	Cell *port_cell = sub->addCell("$ip", ID($input_port));
	port_cell->setParam(ID::WIDTH, 1);
	port_cell->setPort(ID::Y, a);
	TrackedView t(d);
	TrackedRef cell{.kind = TrackedRef::Kind::Instance, .instances = {t.child(u_inv0)}};
	t.checkpoint({&cell});
	top->connect(u_inv0->getPort(ID(Y)), u_inv0->getPort(ID(A)));
	top->remove(u_inv0);
	t.next({&cell});
	EXPECT_EQ(cell.loads.size(), 2u); // i1 and i2
}

TEST_F(NetProtectTest, splitCellGivesTheCellsBetweenItsBarriers)
{
	TrackedView t(d);
	TrackedRef cell{.kind = TrackedRef::Kind::Instance, .instances = {t.child(u_inv2)}};
	t.checkpoint({&cell});
	// a pass maps the cell to two cells
	Wire *mid = top->addWire("\\mid");
	Cell *first = top->addCell("\\first", ID(INV));
	first->setPort(ID(A), u_inv2->getPort(ID(A)));
	first->setPort(ID(Y), mid);
	Cell *second = top->addCell("\\second", ID(INV));
	second->setPort(ID(A), mid);
	second->setPort(ID(Y), u_inv2->getPort(ID(Y)));
	top->remove(u_inv2);
	t.next({&cell});
	EXPECT_TRUE(cell.gone);
	std::vector<const Netlist::Instance *> between = {t.child(first), t.child(second)};
	std::sort(between.begin(), between.end());
	std::vector<const Netlist::Instance *> found = cell.instances;
	std::sort(found.begin(), found.end());
	EXPECT_EQ(found, between);
	EXPECT_TRUE(cell.loads.empty());
}

// the side input comes from other logic, its cells are not between the barriers
TEST_F(NetProtectTest, splitCellWithASideInputGivesOnlyTheNewCell)
{
	Module *and2 = addInv(d, "\\AND2");
	and2->addWire(ID(B))->port_input = true;
	and2->fixup_ports();
	TrackedView t(d);
	TrackedRef cell{.kind = TrackedRef::Kind::Instance, .instances = {t.child(u_inv2)}};
	t.checkpoint({&cell});
	Cell *gate = top->addCell("\\gate", "\\AND2");
	gate->setPort(ID(A), u_inv2->getPort(ID(A)));
	gate->setPort(ID(B), d0);
	gate->setPort(ID(Y), u_inv2->getPort(ID(Y)));
	top->remove(u_inv2);
	t.next({&cell});
	EXPECT_EQ(cell.instances, std::vector<const Netlist::Instance *>{t.child(gate)});
}

// the cell kept its id but a new cell drives its output, the cells between take its place
TEST_F(NetProtectTest, keptCellThatLostItsOutputGivesTheCellsBetween)
{
	TrackedView t(d);
	TrackedRef cell{.kind = TrackedRef::Kind::Instance, .instances = {t.child(u_inv2)}};
	t.checkpoint({&cell});
	Cell *sibling = top->addCell("\\sibling", ID(INV));
	sibling->setPort(ID(A), u_inv2->getPort(ID(A)));
	sibling->setPort(ID(Y), detachPort(u_inv2, ID(Y), "\\dangling"));
	t.next({&cell});
	EXPECT_TRUE(cell.gone);
	EXPECT_FALSE(cell.partial);
	EXPECT_EQ(cell.instances, std::vector<const Netlist::Instance *>{t.child(sibling)});
}

// the output of the kept cell is a wire from its input now, the cell stays the ref and is partial
TEST_F(NetProtectTest, keptCellAroundAWireIsPartial)
{
	TrackedView t(d);
	TrackedRef cell{.kind = TrackedRef::Kind::Instance, .instances = {t.child(u_inv2)}};
	t.checkpoint({&cell});
	top->connect(detachPort(u_inv2, ID(Y), "\\dangling"), u_inv2->getPort(ID(A)));
	t.next({&cell});
	expectKept(cell, t.child(u_inv2), true);
}

// a constant output has no path, the kept cell stays the ref with no flag
TEST_F(NetProtectTest, keptCellWithAConstantOutputKeepsIt)
{
	TrackedView t(d);
	TrackedRef cell{.kind = TrackedRef::Kind::Instance, .instances = {t.child(u_inv2)}};
	t.checkpoint({&cell});
	top->connect(detachPort(u_inv2, ID(Y), "\\dangling"), State::S0);
	t.next({&cell});
	expectKept(cell, t.child(u_inv2), false);
}

// a tie cell and a constant after the kept cell bring no other path, the cell stays the ref
TEST_F(NetProtectTest, gatesWithNoOtherPathAfterAKeptCellKeepIt)
{
	addTieHigh(d);
	Module *and2 = addInv(d, "\\AND2");
	and2->addWire(ID(B))->port_input = true;
	and2->fixup_ports();
	// an inout top port puts a driver on the constant net
	Wire *pad_io = top->addWire("\\pad_io");
	pad_io->port_input = pad_io->port_output = true;
	top->fixup_ports();
	top->connect(pad_io, State::S0);
	TrackedView t(d);
	TrackedRef cell{.kind = TrackedRef::Kind::Instance, .instances = {t.child(u_inv2)}};
	t.checkpoint({&cell});
	SigSpec cut = detachPort(u_inv2, ID(Y), "\\mid");
	Wire *high = top->addWire("\\high");
	Wire *tied = top->addWire("\\tied");
	top->addCell("\\tie_cell", "\\TIEH")->setPort(ID(Y), high);
	addAnd2(top, "\\with_tie", u_inv2->getPort(ID(Y)), high, tied);
	addAnd2(top, "\\with_constant", tied, State::S0, cut);
	t.next({&cell});
	expectKept(cell, t.child(u_inv2), false);
}

// a pass splits a cell and ties one output, a tie cell has no path, no flag
TEST_F(NetProtectTest, splitCellWithATiedOutputIsNoLoss)
{
	addTieHigh(d);
	Cell *adder = addHalfAdder(d, top, SigBit(q, 0));
	TrackedView t(d);
	TrackedRef cell{.kind = TrackedRef::Kind::Instance, .instances = {t.child(adder)}};
	t.checkpoint({&cell});
	Cell *sum = top->addCell("\\sum_inv", ID(INV));
	sum->setPort(ID(A), adder->getPort(ID(A)));
	sum->setPort(ID(Y), adder->getPort(ID(Y)));
	top->addCell("\\tie_cell", "\\TIEH")->setPort(ID(Y), adder->getPort(ID(CO)));
	top->remove(adder);
	t.next({&cell});
	EXPECT_TRUE(cell.gone);
	EXPECT_FALSE(cell.partial);
	EXPECT_EQ(cell.instances, std::vector<const Netlist::Instance *>{t.child(sum)});
}

// a new scope has the id and an inverter after it, its cells count as the id cells, the scope stays the ref
TEST_F(NetProtectTest, scopeWithTheIdKeepsIt)
{
	TrackedView t(d);
	TrackedRef cell{.kind = TrackedRef::Kind::Instance, .instances = {t.child(u_inv2)}};
	t.checkpoint({&cell});
	Cell *wrapper = top->addCell("\\wrapper", "\\sub");
	wrapper->attributes = u_inv2->attributes;
	wrapper->setPort(ID(a), u_inv2->getPort(ID(A)));
	Wire *wrapped = top->addWire("\\wrapped", 4);
	wrapper->setPort(ID(y), wrapped);
	Cell *inverter = top->addCell("\\after_scope", ID(INV));
	inverter->setPort(ID(A), SigBit(wrapped, 0));
	inverter->setPort(ID(Y), u_inv2->getPort(ID(Y)));
	top->remove(u_inv2);
	t.next({&cell});
	expectKept(cell, t.child(wrapper), false);
}

// a pad after the kept cell drives an inout top port, the cell stays the ref with no flag
TEST_F(NetProtectTest, padAfterAKeptCellKeepsIt)
{
	out->port_input = true;
	top->fixup_ports();
	TrackedView t(d);
	TrackedRef cell{.kind = TrackedRef::Kind::Instance, .instances = {t.child(u_inv2)}};
	t.checkpoint({&cell});
	Cell *pad = addBidiCell(d, top, detachPort(u_inv2, ID(Y), "\\mid"));
	Module *bidi = d->module("\\BIDI");
	bidi->addWire(ID(I))->port_input = true;
	bidi->fixup_ports();
	pad->setPort(ID(I), u_inv2->getPort(ID(Y)));
	t.next({&cell});
	expectKept(cell, t.child(u_inv2), false);
}

// other logic drives one of two old outputs, the ref keeps the cell and is partial
TEST_F(NetProtectTest, otherLogicOnOneOfTwoOutputsIsPartial)
{
	Cell *adder = addHalfAdder(d, top, SigBit(q, 0));
	TrackedView t(d);
	TrackedRef cell{.kind = TrackedRef::Kind::Instance, .instances = {t.child(adder)}};
	t.checkpoint({&cell});
	Cell *other = top->addCell("\\other", ID(INV));
	other->setPort(ID(A), SigBit(q, 1));
	other->setPort(ID(Y), detachPort(adder, ID(CO), "\\dangling"));
	t.next({&cell});
	expectKept(cell, t.child(adder), true);
}

// a kept cell with only outputs, other logic drives one, the region is no fan-in cone of that logic
TEST_F(NetProtectTest, otherLogicOnAnOutputOnlyCellIsPartial)
{
	Cell *adder = addHalfAdder(d, top, State::S0);
	TrackedView t(d);
	TrackedRef cell{.kind = TrackedRef::Kind::Instance, .instances = {t.child(adder)}};
	t.checkpoint({&cell});
	Cell *other = top->addCell("\\other", ID(INV));
	other->setPort(ID(A), d0);
	other->setPort(ID(Y), detachPort(adder, ID(CO), "\\dangling"));
	t.next({&cell});
	expectKept(cell, t.child(adder), true);
}

TEST_F(NetProtectTest, deletedCellGivesNoPins)
{
	TrackedView t(d);
	TrackedRef cell{.kind = TrackedRef::Kind::Instance, .instances = {t.child(u_inv2)}};
	t.checkpoint({&cell});
	top->remove(u_inv2);
	t.next({&cell});
	EXPECT_TRUE(cell.instances.empty());
	EXPECT_TRUE(cell.loads.empty());
}

// the wire lost its id, the driver barrier finds the net
TEST_F(NetProtectTest, netBarrierFindsTheNetOfItsScope)
{
	TrackedView t(d);
	TrackedRef net{.kind = TrackedRef::Kind::Net, .nets = {t.child(u_inv2)->pins[0]->net}};
	t.checkpoint({&net});
	// splitnets drops the anchors of the wire
	p->attributes.clear();
	t.next({&net});
	EXPECT_EQ(net.nets, std::vector<const Netlist::Net *>{t.child(u_inv2)->pins[0]->net});
}

// the driver is gone, the wire still names the net
TEST_F(NetProtectTest, netWireFindsTheNetWithNoDriver)
{
	TrackedView t(d);
	TrackedRef net{.kind = TrackedRef::Kind::Net, .nets = {t.child(u_sub)->pins[0]->net}};
	t.checkpoint({&net});
	top->remove(u_inv0);
	t.next({&net});
	EXPECT_EQ(net.nets, std::vector<const Netlist::Net *>{t.child(u_sub)->pins[0]->net});
}

// a pass copies the wire with its id, two wires with the id are twins
TEST_F(NetProtectTest, copiedNetWireIsATwin)
{
	TrackedView t(d);
	TrackedRef net{.kind = TrackedRef::Kind::Net, .nets = {t.child(u_sub)->pins[0]->net}};
	t.checkpoint({&net});
	top->remove(u_inv0);
	u_sub->setPort(ID(a), top->addWire(NEW_ID, d0));
	t.next({&net});
	EXPECT_TRUE(net.nets.empty());
}

TEST_F(NetProtectTest, newBarriersSkipIdsInUse)
{
	IdString id_attr;
	{
		TrackedView first(d);
		TrackedRef in_sub = pinRef({first.view->instance(i1, first.child(u_sub))->pins[0]});
		first.checkpoint({&in_sub});
		id_attr = d->twines().find("\\netview_ref");
		Cell *read_back = barriersOf(sub)[0];
		read_back->attributes[id_attr] = Const(read_back->attributes.at(id_attr).as_int() + 1000);
	}
	TrackedView second(d);
	TrackedRef in_top = pinRef({second.child(u_inv2)->pins[0]});
	TrackedRef again = pinRef({second.child(u_inv0)->pins[0]});
	second.checkpoint({&in_top, &again});
	std::vector<Cell *> barriers = barriersOf(top);
	ASSERT_EQ(barriers.size(), 4u);
	for (Cell *barrier : barriersOf(sub))
		barriers.push_back(barrier);
	pool<int> ids;
	for (Cell *barrier : barriers)
		ids.insert(barrier->attributes.at(id_attr).as_int());
	EXPECT_EQ(GetSize(ids), GetSize(barriers));
}

TEST_F(NetProtectTest, inoutPinsKeepTheirCells)
{
	ensurePasses();
	Cell *b = addBidiCell(d, top, d0);
	Module *m = d->addModule("\\m");
	Wire *io = m->addWire("\\io");
	io->port_input = io->port_output = true;
	m->fixup_ports();
	m->addCell("\\b", "\\BIDI")->setPort("\\IO", io);
	top->addCell("\\u_m", "\\m")->setPort("\\io", d0);
	TrackedView t(d);
	TrackedRef ref = pinRef({t.child(b)->pins[0], t.child(top->cell("\\u_m"))->pins[0]});
	t.checkpoint({&ref});
	EXPECT_TRUE(barriersOf(top).empty());
	EXPECT_EQ(b->getPort(d->twines().find("\\IO")), SigSpec(d0));
	EXPECT_TRUE(b->get_bool_attribute(ID::keep));
	Pass::call(d, "flatten");
	ASSERT_EQ(top->cell("\\u_m")->type, m->name); // a flattened u_m leaves a $scopeinfo cell u_m
	t.next({&ref});
	EXPECT_EQ(sortedPins(ref.pins), sortedPins({t.child(b)->pins[0], t.child(top->cell("\\u_m"))->pins[0]}));
}

TEST_F(NetProtectTest, pinRefKeepsEachOfItsPins)
{
	Cell *u_c = top->addCell("\\u_c", ID(INV));
	u_c->setPort(ID(A), State::S0);
	TrackedView t(d);
	TrackedRef ref = pinRef({t.child(u_c)->pins[0], t.child(u_inv2)->pins[0], t.child(u_sub)->findPin("a", 0)});
	t.checkpoint({&ref});
	t.next({&ref});
	Pins expected = {t.child(u_c)->pins[0], t.child(u_inv2)->pins[0], t.child(u_sub)->findPin("a", 0)};
	EXPECT_EQ(sortedPins(ref.pins), sortedPins(expected));
}

TEST_F(NetProtectTest, renamedPortOfAFeedthroughKeepsItsDirection)
{
	ensurePasses();
	Module *feed = d->addModule("\\feed");
	Wire *feed_b = feed->addWire("\\b");
	feed_b->port_output = true;
	Wire *feed_d = feed->addWire("\\d", 2);
	feed_d->port_input = true;
	feed->fixup_ports();
	feed->connect(feed_b, SigBit(feed_d, 1));
	feed->addCell("\\g", ID(INV))->setPort(ID(A), SigBit(feed_d, 1));
	Cell *u_f = top->addCell("\\u_f", "\\feed");
	u_f->setPort("\\d", SigSpec(q).extract(0, 2));
	TrackedView t(d);
	TrackedRef ref = pinRef({t.child(u_f)->findPin("d", 1)});
	t.checkpoint({&ref});
	Pass::call(d, "splitnets -ports feed");
	t.next({&ref});
	ASSERT_EQ(ref.pins.size(), 1u);
	EXPECT_EQ(ref.pins[0]->inst, t.child(u_f));
	EXPECT_EQ(ref.pins[0]->dir(), RTLIL::PD_INPUT);
}

TEST_F(NetProtectTest, pinRefFindsTopPins)
{
	Wire *o = top->addWire("\\o");
	o->port_output = true;
	Wire *thru = top->addWire("\\thru");
	thru->port_output = true;
	top->fixup_ports();
	top->connect(o, State::S0);
	top->connect(thru, in);
	TrackedView t(d);
	TrackedRef port = pinRef({t.view->top()->findPin("in", 0)});
	Pins ref_pins = {t.view->top()->findPin("in", 0), t.view->top()->findPin("o", 0), t.child(u_inv0)->pins[0]};
	TrackedRef ref = pinRef(ref_pins);
	t.checkpoint({&port, &ref});
	top->rename(in, "\\in2");
	top->rename(out, "\\in");
	top->fixup_ports();
	t.next({&port, &ref});
	EXPECT_EQ(port.pins, Pins{t.view->top()->findPin("in2", 0)});
	Pins expected = {t.view->top()->findPin("in2", 0), t.view->top()->findPin("o", 0), t.child(u_inv0)->pins[0]};
	EXPECT_EQ(sortedPins(ref.pins), sortedPins(expected));
}

// flatten dissolves a scope with a public name, the ref follows its cell
// flatten keeps no name of a scope with a private name, so the checkpoint keeps the scope
TEST_F(NetProtectTest, flattenDissolvesOnlyAPublicScopeOfARef)
{
	ensurePasses();
	Cell *u_private = top->addCell("$u_private", "\\sub");
	u_private->setPort(ID(a), d0);
	TrackedView t(d);
	TrackedRef cell{.kind = TrackedRef::Kind::Instance, .instances = {t.view->instance(i1, t.child(u_sub))}};
	TrackedRef private_cell{.kind = TrackedRef::Kind::Instance};
	private_cell.instances = {t.view->instance(i1, t.child(u_private))};
	t.checkpoint({&cell, &private_cell});
	Pass::call(d, "flatten");
	ASSERT_EQ(top->cell("\\u_sub")->type, ID($scopeinfo));
	ASSERT_EQ(top->cell("$u_private"), u_private);
	t.next({&cell, &private_cell});
	EXPECT_EQ(cell.instances, std::vector<const Netlist::Instance *>{t.child(top->cell("\\u_sub.i1"))});
	ASSERT_EQ(private_cell.instances.size(), 1u);
	EXPECT_EQ(private_cell.instances[0], t.view->instance(i1, t.child(u_private)));
	t.tracker.unprotect(d);
	EXPECT_FALSE(u_private->has_attribute(ID::keep_hierarchy));
}

// Copy has the id of u_sub2.i1, checkpoint gives it its own
TEST_F(NetProtectTest, flattenGivesATwinOfACopyItsOwnPath)
{
	ensurePasses();
	Module *mid = d->addModule("\\mid");
	Wire *mid_a = mid->addWire("\\a");
	mid_a->port_input = true;
	mid->fixup_ports();
	mid->addCell("\\u_sub", "\\sub")->setPort(ID(a), mid_a);
	top->addCell("$p", "\\mid")->setPort(ID(a), d0);
	Cell *u_sub2 = top->addCell("\\u_sub2", "\\sub");
	u_sub2->setPort(ID(a), d0);
	TrackedView t(d);
	TrackedRef first{.kind = TrackedRef::Kind::Instance, .instances = {t.view->instance(i1, t.child(u_sub))}};
	t.checkpoint({&first});
	Pass::call(d, "flatten top/u_sub");
	Cell *copy = top->cell("\\u_sub.i1");
	ASSERT_NE(copy, nullptr);
	t.next({&first});
	TrackedRef on_copy{.kind = TrackedRef::Kind::Instance, .instances = {t.child(copy)}};
	TrackedRef in_sub2{.kind = TrackedRef::Kind::Instance, .instances = {t.view->instance(i1, t.child(u_sub2))}};
	t.checkpoint({&on_copy, &in_sub2});
	Pass::call(d, "flatten");
	t.next({&on_copy, &in_sub2});
	EXPECT_EQ(on_copy.instances, std::vector<const Netlist::Instance *>{t.child(copy)});
	EXPECT_EQ(in_sub2.instances.size(), 1u);
}

// flatten keeps the scope of a hierarchical pin ref, the pin stays
TEST_F(NetProtectTest, flattenKeepsTheScopeOfAHierPin)
{
	ensurePasses();
	TrackedView t(d);
	TrackedRef ref = pinRef({t.child(u_sub)->findPin("a", 0)});
	t.checkpoint({&ref});
	Pass::call(d, "flatten");
	ASSERT_NE(top->cell("\\u_sub"), nullptr);
	t.next({&ref});
	EXPECT_EQ(ref.pins, Pins{t.child(u_sub)->findPin("a", 0)});
}

// a private scope above a ref keeps its public parent too
TEST_F(NetProtectTest, flattenKeepsTheParentOfAPrivateScope)
{
	ensurePasses();
	Module *wrap = d->addModule("\\wrap");
	Wire *wrap_a = wrap->addWire(ID(a));
	wrap_a->port_input = true;
	wrap->fixup_ports();
	Cell *inner = wrap->addCell("$inner", "\\sub");
	inner->setPort(ID(a), wrap_a);
	Cell *u_wrap = top->addCell("\\u_wrap", "\\wrap");
	u_wrap->setPort(ID(a), d0);
	TrackedView t(d);
	TrackedRef ref = pinRef({t.view->instance(i1, t.view->instance(inner, t.child(u_wrap)))->pins[0]});
	t.checkpoint({&ref});
	Pass::call(d, "flatten");
	ASSERT_NE(top->cell("\\u_wrap"), nullptr);
	t.tracker.unprotect(d);
	EXPECT_FALSE(u_wrap->has_attribute(ID::keep_hierarchy));
}

// flatten keeps a scope that a net ref touches, the net stays one segment
TEST_F(NetProtectTest, flattenKeepsTheScopeOnANet)
{
	ensurePasses();
	TrackedView t(d);
	TrackedRef net{.kind = TrackedRef::Kind::Net, .nets = {t.child(u_inv2)->pins[0]->net}};
	t.checkpoint({&net});
	Pass::call(d, "flatten");
	t.next({&net});
	ASSERT_NE(top->cell("\\u_sub"), nullptr);
	EXPECT_EQ(net.nets, Netlist::NetList{t.child(u_inv2)->pins[0]->net});
}

// an output on a constant has no loads, the ref is lost with its scope
TEST_F(NetProtectTest, scopeOutputOnAConstantIsLostWithItsScope)
{
	sub->addCell("\\i3", ID(INV))->setPort(ID(A), SigBit(y, 0));
	u_sub->setPort(ID(y), State::S0);
	u_inv2->setPort(ID(A), State::S0);
	TrackedView t(d);
	TrackedRef ref = pinRef({t.child(u_sub)->findPin("y", 0)});
	t.checkpoint({&ref});
	top->remove(u_sub);
	t.next({&ref});
	EXPECT_TRUE(ref.gone);
}

// splitnets drops the port wire anchors, the port name finds the pin
TEST_F(NetProtectTest, topPortFindsItsPinByName)
{
	TrackedView t(d);
	TrackedRef port = pinRef({t.view->top()->findPin("q", 1)});
	t.checkpoint({&port});
	q->attributes.clear();
	t.next({&port});
	EXPECT_EQ(port.pins, Pins{t.view->top()->findPin("q", 1)});
}

// one port wire lost its id, its name finds the pin next to the port that its id finds
TEST_F(NetProtectTest, topPortByNameNextToAPortById)
{
	TrackedView t(d);
	TrackedRef ports = pinRef({t.view->top()->findPin("in", 0), t.view->top()->findPin("q", 1)});
	t.checkpoint({&ports});
	q->attributes.clear();
	t.next({&ports});
	Pins expected = {t.view->top()->findPin("in", 0), t.view->top()->findPin("q", 1)};
	EXPECT_EQ(sortedPins(ports.pins), sortedPins(expected));
}

// Wire in has the next free id, like from another yosys run
TEST_F(NetProtectTest, newIdSkipsTheIdOfAnEarlierWire)
{
	TrackedView t(d);
	TrackedRef ref = pinRef({t.view->top()->findPin("s", 0)});
	t.checkpoint({&ref});
	IdString id_attr = d->twines().find("\\netview_ref");
	// Scope cells get ids too
	int last_id = s->attributes.at(id_attr).as_int();
	for (Cell *cell : top->cells()) {
		if (cell->has_attribute(id_attr))
			last_id = std::max(last_id, cell->attributes.at(id_attr).as_int());
	}
	in->attributes[id_attr] = Const(last_id + 1);
	t.next({&ref});
	t.checkpoint({&ref});
	t.next({&ref});
	EXPECT_EQ(ref.pins, Pins{t.view->top()->findPin("s", 0)});
}

// New reader on the cut wire keeps the driver pin
TEST_F(NetProtectTest, readerOnADriverCutWireKeepsTheDriverPin)
{
	TrackedView t(d);
	TrackedRef ref = pinRef({t.child(u_inv0)->pins[1]});
	TrackedRef scope_ref = pinRef({t.child(u_sub)->findPin("y", 0)});
	t.checkpoint({&ref, &scope_ref});
	top->addCell("\\reader", ID(INV))->setPort(ID(A), u_inv0->getPort(ID(Y)));
	top->addCell("\\u_reader", "\\sub")->setPort(ID(a), u_inv0->getPort(ID(Y)));
	top->addCell("\\u_reader2", "\\sub")->setPort(ID(a), u_sub->getPort(ID(y))[0]);
	t.next({&ref, &scope_ref});
	EXPECT_FALSE(ref.gone);
	EXPECT_EQ(ref.pins, Pins{t.child(u_inv0)->pins[1]});
	EXPECT_EQ(scope_ref.pins, Pins{t.child(u_sub)->findPin("y", 0)});
}

// Same with a retyped driver
TEST_F(NetProtectTest, readerOnTheCutWireOfARetypedDriverKeepsTheDriverPin)
{
	IdString z = d->twines().add("\\Z");
	Module *inv_z = d->addModule("\\INVZ");
	inv_z->addWire(ID(A))->port_input = true;
	inv_z->addWire(z)->port_output = true;
	inv_z->fixup_ports();
	inv_z->set_bool_attribute(ID::blackbox);
	TrackedView t(d);
	TrackedRef ref = pinRef({t.child(u_inv0)->pins[1]});
	t.checkpoint({&ref});
	SigSpec cut = u_inv0->getPort(ID(Y));
	u_inv0->unsetPort(ID(Y));
	u_inv0->setPort(z, cut);
	u_inv0->type = inv_z->name;
	top->addCell("\\reader", ID(INV))->setPort(ID(A), cut);
	t.next({&ref});
	EXPECT_EQ(ref.pins, Pins{t.child(u_inv0)->findPin("Z", 0)});
}

// New load on the cut wire of a load pin, ref stays on the old pin
TEST_F(NetProtectTest, newLoadOnALoadCutWireIsNoPinOfTheRef)
{
	TrackedView t(d);
	TrackedRef ref = pinRef({t.child(u_inv2)->pins[0]});
	t.checkpoint({&ref});
	top->addCell("\\other", ID(INV))->setPort(ID(A), u_inv2->getPort(ID(A)));
	t.next({&ref});
	EXPECT_EQ(ref.pins, Pins{t.child(u_inv2)->pins[0]});
}

// Net ref survives feedthrough joins, rename and splitnets
TEST_F(NetProtectTest, netRefOfAFeedthroughNetKeepsItsNet)
{
	ensurePasses();
	Wire *beside = top->addWire("\\w");
	Wire *bit_beside = top->addWire("\\w2");
	addFeedthrough(d, top, "\\u_ft", d0, beside);
	addFeedthrough(d, top, "\\u_ft2", SigBit(q, 2), bit_beside);
	top->addCell("\\u_load", ID(INV))->setPort(ID(A), beside);
	top->addCell("\\u_load2", ID(INV))->setPort(ID(A), bit_beside);
	Cell *bit_load = top->addCell("\\u_bit_load", ID(INV));
	bit_load->setPort(ID(A), SigBit(q, 2));
	Wire *alias = top->addWire("\\zz");
	top->connect(alias, d0);
	TrackedView t(d);
	TrackedRef renamed{.kind = TrackedRef::Kind::Net, .nets = {t.child(u_sub)->pins[0]->net}};
	TrackedRef split{.kind = TrackedRef::Kind::Net, .nets = {t.child(bit_load)->pins[0]->net}};
	t.checkpoint({&renamed, &split});
	top->rename(alias, d->twines().add("\\a0"));
	Pass::call(d, "splitnets -ports top");
	t.next({&renamed, &split});
	EXPECT_EQ(renamed.nets, Netlist::NetList{t.child(u_sub)->pins[0]->net});
	EXPECT_EQ(split.nets, Netlist::NetList{t.child(bit_load)->pins[0]->net});
}

// Cut wire with a public name from rename -enumerate names no net
TEST_F(NetProtectTest, publicCutWireNamesNoNet)
{
	TrackedView t(d);
	TrackedRef ref = pinRef({t.child(u_inv0)->pins[1]});
	t.checkpoint({&ref});
	top->rename(u_inv0->getPort(ID(Y)).as_wire(), d->twines().add("\\_0_"));
	NetView view(d);
	EXPECT_EQ(topChild(view, u_inv0)->pins[1]->net->name.wire, "d0");
}

// unprotect undoes a cut wire chain, keeps the net name and init
static void expectCutWireChainUnprotected(Design *d, Module *top, Cell *u_inv0, Cell *u_sub, bool sorted)
{
	Wire *hidden = top->addWire("$hidden");
	hidden->attributes[ID::init] = State::S1;
	u_inv0->setPort(ID(Y), hidden);
	u_sub->setPort(ID(a), hidden);
	TrackedView t(d);
	TrackedRef ref = pinRef({t.child(u_inv0)->pins[1]});
	t.checkpoint({&ref});
	Cell *reader = top->addCell("\\reader", ID(INV));
	reader->setPort(ID(A), u_inv0->getPort(ID(Y)));
	t.next({&ref});
	t.checkpoint({&ref});
	Wire *copy = top->addWire("$copy");
	top->connect(copy, u_inv0->getPort(ID(Y)));
	// Sorted, only moveCutInits keeps the init
	if (sorted)
		top->sort();
	t.tracker.unprotect(d);
	top->check();
	SigMap sigmap(top);
	EXPECT_EQ(u_inv0->getPort(ID(Y)), SigSpec(hidden));
	EXPECT_EQ(sigmap(reader->getPort(ID(A))), sigmap(hidden));
	EXPECT_EQ(sigmap(copy), sigmap(hidden));
	EXPECT_EQ(hidden->attributes[ID::init], Const(State::S1));
	NetView view(d);
	EXPECT_EQ(topChild(view, u_inv0)->pins[1]->net->name.wire, "$hidden");
}

TEST_F(NetProtectTest, unprotectPutsACutWireBackOnTheNet) { expectCutWireChainUnprotected(d, top, u_inv0, u_sub, false); }

TEST_F(NetProtectTest, unprotectSortedPutsACutWireBackOnTheNet) { expectCutWireChainUnprotected(d, top, u_inv0, u_sub, true); }

// see keepFeedthroughsBelow
TEST_F(NetProtectTest, flattenKeepsANestedScopeOnAThroughScopePin)
{
	ensurePasses();
	Cell *u_wrap = addWrap(d, top, d0, true);
	TrackedView t(d);
	TrackedRef ref = pinRef({t.child(u_wrap)->findPin("a", 0)});
	EXPECT_TRUE(flattenKeepsInner(d, t, ref));
}

TEST_F(NetProtectTest, flattenKeepsANestedScopeOnAThroughScopeCell)
{
	ensurePasses();
	Cell *u_wrap = addWrap(d, top, d0, true);
	TrackedView t(d);
	TrackedRef ref{.kind = TrackedRef::Kind::Instance, .instances = {t.child(u_wrap)}};
	EXPECT_TRUE(flattenKeepsInner(d, t, ref));
}

TEST_F(NetProtectTest, flattenDissolvesANestedScopeWithNoFeedthroughOnAThroughScopePin)
{
	ensurePasses();
	Cell *u_wrap = addWrap(d, top, d0, false);
	TrackedView t(d);
	TrackedRef ref = pinRef({t.child(u_wrap)->findPin("a", 0)});
	EXPECT_FALSE(flattenKeepsInner(d, t, ref));
}

// Second barrier, net keeps its name
TEST_F(NetProtectTest, chainOfCutWiresNamesNoNet)
{
	Wire *hidden = top->addWire("$hidden");
	u_inv0->setPort(ID(Y), hidden);
	u_sub->setPort(ID(a), hidden);
	TrackedView t(d);
	TrackedRef ref{.kind = TrackedRef::Kind::Net, .nets = {t.child(u_inv0)->pins[1]->net}};
	t.checkpoint({&ref});
	Cell *reader = top->addCell("\\reader", ID(INV));
	reader->setPort(ID(A), u_inv0->getPort(ID(Y)));
	t.next({&ref});
	t.checkpoint({&ref});
	top->sort(); // Older barrier first
	NetView view(d);
	EXPECT_EQ(topChild(view, u_inv0)->pins[1]->net->name.wire, "$hidden");
	EXPECT_EQ(topChild(view, reader)->pins[0]->net->name.wire, "$hidden");
}

// New cut keeps the old cut wire name
TEST_F(NetProtectTest, newDriverCutKeepsCutWireName)
{
	TrackedView t(d);
	TrackedRef ref{.kind = TrackedRef::Kind::Net, .nets = {t.child(u_inv0)->pins[1]->net}};
	t.checkpoint({&ref});
	Wire *cut = u_inv0->getPort(ID(Y)).as_wire();
	Cell *reader = top->addCell("\\reader", ID(INV));
	reader->setPort(ID(A), cut);
	for (Cell *barrier : barriersOf(top)) {
		if (barrier->getPort(ID(A)) == cut)
			barrier->setPort(ID(A), in);
	}
	t.next({&ref});
	TrackedRef again{.kind = TrackedRef::Kind::Net, .nets = {t.child(u_inv0)->pins[1]->net}};
	t.checkpoint({&ref, &again});
	NetView view(d);
	EXPECT_EQ(topChild(view, reader)->pins[0]->net->name.wire, cut->name.str());
	top->sort();
	NetView sorted(d);
	EXPECT_EQ(topChild(sorted, reader)->pins[0]->net->name.wire, cut->name.str());
	t.tracker.unprotect(d);
	NetView unprotected(d);
	EXPECT_EQ(topChild(unprotected, reader)->pins[0]->net->name.wire, cut->name.str());
}

// opt_expr joins the cut wire to another driver, ref goes on as loads
TEST_F(NetProtectTest, cutWireJoinedToAnotherDriverIsNoDriverOfTheRef)
{
	Module *and2 = addInv(d, "\\AND2");
	and2->addWire(ID(B))->port_input = true;
	and2->fixup_ports();
	Wire *gate_out = top->addWire("\\gate_out");
	addAnd2(top, "\\gate", in, d0, gate_out);
	Cell *load = top->addCell("\\load", ID(INV));
	load->setPort(ID(A), gate_out);
	Cell *gate = top->cell(d->twines().find("\\gate"));
	TrackedView t(d);
	TrackedRef ref = pinRef({t.child(gate)->findPin("Y", 0)});
	t.checkpoint({&ref});
	SigSpec cut = gate->getPort(ID(Y));
	top->remove(gate);
	top->connect(cut, d0);
	t.next({&ref});
	EXPECT_TRUE(ref.gone);
	EXPECT_TRUE(ref.pins.empty());
	EXPECT_EQ(ref.loads, Pins{t.child(load)->pins[0]});
}

// opt_merge joins twin into kept, kept ref stays on its pin
TEST_F(NetProtectTest, mergedTwinOnACutWireKeepsTheDriverPin)
{
	addTieHigh(d);
	Cell *kept = top->addCell("\\kept", "\\TIEH");
	kept->setPort(ID(Y), top->addWire("\\high"));
	Cell *twin = top->addCell("\\twin", "\\TIEH");
	twin->setPort(ID(Y), top->addWire("\\high2"));
	TrackedView t(d);
	TrackedRef kept_ref = pinRef({t.child(kept)->pins[0]});
	TrackedRef twin_ref = pinRef({t.child(twin)->pins[0]}); // barrier reads the kept cut wire
	t.checkpoint({&kept_ref, &twin_ref});
	top->connect(twin->getPort(ID(Y)), kept->getPort(ID(Y)));
	top->remove(twin);
	t.next({&kept_ref, &twin_ref});
	EXPECT_EQ(kept_ref.pins, Pins{t.child(kept)->pins[0]});
}

// the ref goes on as its loads
TEST_F(NetProtectTest, checkpointOfAWireRefAnchorsItsLoads)
{
	TrackedView t(d);
	TrackedRef ref = pinRef({t.child(u_inv0)->pins[1]});
	t.checkpoint({&ref});
	// opt_expr turns the driver into a wire
	top->connect(u_inv0->getPort(ID(Y)), u_inv0->getPort(ID(A)));
	top->remove(u_inv0);
	t.next({&ref});
	size_t load_count = ref.loads.size();
	ASSERT_NE(load_count, 0u);
	t.checkpoint({&ref});
	t.next({&ref});
	EXPECT_FALSE(ref.gone);
	EXPECT_EQ(ref.pins.size(), load_count);
	EXPECT_TRUE(ref.loads.empty());
}

// an instance ref cannot hold pins, its loads must not stand in for its cells
TEST_F(NetProtectTest, checkpointOfAWireCellRefSkipsItsLoads)
{
	TrackedView t(d);
	TrackedRef cell{.kind = TrackedRef::Kind::Instance, .instances = {t.child(u_inv0)}};
	t.checkpoint({&cell});
	top->connect(u_inv0->getPort(ID(Y)), u_inv0->getPort(ID(A)));
	top->remove(u_inv0);
	t.next({&cell});
	ASSERT_FALSE(cell.loads.empty()); // i1 and i2 in u_sub
	t.checkpoint({&cell});
	t.next({&cell});
	EXPECT_TRUE(cell.gone);
	EXPECT_TRUE(cell.instances.empty());
	EXPECT_TRUE(cell.port_cuts.empty());
}

// BUF4 is a buffer with 4-bit ports
struct BusBufferLibrary : Netlist::CellLibrary {
	bool describe(Netlist::CellType &type) override
	{
		if (type.name != "BUF4")
			return false;
		type.ports = {{.name = "A", .width = 4, .from = 3, .dir = RTLIL::PD_INPUT, .vector = true},
			      {.name = "Y", .width = 4, .from = 3, .dir = RTLIL::PD_OUTPUT, .vector = true}};
		type.is_buffer = true;
		return true;
	}
};

// the loads behind a bus buffer are the loads of each bit the wire feeds
TEST_F(NetProtectTest, loadsBehindPassABusBuffer)
{
	Wire *bo = top->addWire("\\bo", 4);
	bo->port_output = true;
	top->fixup_ports();
	SigSpec buf_a = {State::S0, State::S0, out, out}; // bits 0 and 1 read out
	Cell *u_buf = top->addCell("\\u_buf", "\\BUF4");
	u_buf->setPort(ID(A), buf_a);
	u_buf->setPort(ID(Y), bo);
	BusBufferLibrary library;
	auto view = std::make_unique<NetView>(d, &library);
	NetTracker tracker;
	TrackedRef cell{.kind = TrackedRef::Kind::Instance, .instances = {topChild(*view, u_inv2)}};
	tracker.checkpoint(*view, {&cell});
	top->connect(u_inv2->getPort(ID(Y)), u_inv2->getPort(ID(A)));
	top->remove(u_inv2);
	view = std::make_unique<NetView>(d, &library);
	tracker.resolve(*view, {&cell});
	Pins loads = {view->top()->findPin("out", 0), view->top()->findPin("bo", 0), view->top()->findPin("bo", 1)};
	EXPECT_EQ(sortedPins(cell.loads), sortedPins(loads));
}

// flatten copies a barrier with its id
TEST_F(NetProtectTest, copyOfABarrierGetsItsOwnId)
{
	TrackedView t(d);
	TrackedRef first = pinRef({t.child(u_inv2)->pins[0]});
	t.checkpoint({&first});
	Wire *cut = top->addWire("$cut");
	cut->set_bool_attribute(d->twines().find("\\netview_cut"));
	Cell *copy = top->addCell("$copy", barriersOf(top)[0]);
	copy->setPort(ID::A, in);
	copy->setPort(ID::Y, cut);
	u_inv0->setPort(ID(A), cut);
	t.view = std::make_unique<NetView>(d);
	first = pinRef({t.child(u_inv2)->pins[0]});
	TrackedRef second = pinRef({t.child(u_inv0)->pins[0]});
	t.checkpoint({&first, &second});
	t.next({&first, &second});
	EXPECT_EQ(first.pins, Pins{t.child(u_inv2)->pins[0]});
	EXPECT_EQ(second.pins, Pins{t.child(u_inv0)->pins[0]});
}

// a pass put a second load on the cut wire
TEST_F(NetProtectTest, pinOnASharedCutWireGetsItsOwnBarrier)
{
	TrackedView t(d);
	TrackedRef ref = pinRef({t.child(u_inv2)->pins[0]});
	t.checkpoint({&ref});
	top->addCell("\\other", ID(INV))->setPort(ID(A), u_inv2->getPort(ID(A)));
	t.view = std::make_unique<NetView>(d);
	ref = pinRef({t.child(u_inv2)->pins[0]});
	t.checkpoint({&ref});
	t.next({&ref});
	EXPECT_EQ(ref.pins, Pins{t.child(u_inv2)->pins[0]});
}

// Output port on the cut wire, like after buffer removal
TEST_F(NetProtectTest, pinOnACutWireWithAPortGetsItsOwnBarrier)
{
	TrackedView t(d);
	TrackedRef ref = pinRef({t.child(u_inv2)->pins[0]});
	t.checkpoint({&ref});
	Wire *port = top->addWire("\\port");
	port->port_output = true;
	top->fixup_ports();
	top->connect(port, u_inv2->getPort(ID(A)));
	t.view = std::make_unique<NetView>(d);
	ref = pinRef({t.child(u_inv2)->pins[0]});
	t.checkpoint({&ref});
	t.next({&ref});
	EXPECT_EQ(ref.pins, Pins{t.child(u_inv2)->pins[0]});
}

// the cell of a load pin became a wire, the pin goes on as its leaf loads, its paths as all loads there
TEST_F(NetProtectTest, loadPinOfACellThatBecameAWireTakesThePortLoads)
{
	Cell *load = top->addCell("\\load", ID(INV));
	load->setPort(ID(A), out);
	TrackedView t(d);
	TrackedRef ref = pinRef({t.child(u_inv2)->pins[0]});
	t.checkpoint({&ref});
	top->connect(u_inv2->getPort(ID(Y)), u_inv2->getPort(ID(A)));
	top->remove(u_inv2);
	t.next({&ref});
	EXPECT_FALSE(ref.gone);
	EXPECT_EQ(ref.pins, Pins{t.child(load)->pins[0]});
	EXPECT_EQ(sortedPins(ref.loads), sortedPins({t.child(load)->pins[0], t.view->top()->findPin("out", 0)}));
	t.checkpoint({&ref}); // loads of a kept pin are no pins of it, see CheckpointWriter::write
	t.next({&ref});
	EXPECT_EQ(ref.pins, Pins{t.child(load)->pins[0]});
	EXPECT_TRUE(ref.loads.empty());
}

// as above with a load behind the barrier of another ref, no port
TEST_F(NetProtectTest, loadPinOfACellThatBecameAWireTakesTheLoadsBehindOtherRefs)
{
	Wire *mid = top->addWire("\\mid");
	u_inv2->setPort(ID(Y), mid);
	Cell *load = top->addCell("\\load", ID(INV));
	load->setPort(ID(A), mid);
	Cell *other = top->addCell("\\other", ID(INV));
	other->setPort(ID(A), mid);
	TrackedView t(d);
	TrackedRef ref = pinRef({t.child(u_inv2)->pins[0]});
	TrackedRef other_ref = pinRef({t.child(other)->pins[0]});
	t.checkpoint({&ref, &other_ref});
	top->connect(u_inv2->getPort(ID(Y)), u_inv2->getPort(ID(A)));
	top->remove(u_inv2);
	t.next({&ref, &other_ref});
	EXPECT_EQ(ref.pins, Pins{t.child(load)->pins[0]});
	EXPECT_EQ(sortedPins(ref.loads), sortedPins({t.child(load)->pins[0], t.child(other)->pins[0]}));
}

// Port added after checkpoint, outside loads are not ref pins
TEST_F(NetProtectTest, portOnALoadCutWireKeepsThePin)
{
	TrackedView t(d);
	TrackedRef ref = pinRef({t.child(u_inv2)->pins[0]});
	t.checkpoint({&ref});
	Wire *port = top->addWire("\\port");
	port->port_output = true;
	top->fixup_ports();
	top->connect(port, u_inv2->getPort(ID(A)));
	t.next({&ref});
	EXPECT_EQ(ref.pins, Pins{t.child(u_inv2)->pins[0]});
}

// As above with a retyped load, port does not drop the new pin
TEST_F(NetProtectTest, portOnALoadCutWireKeepsARetypedPin)
{
	TrackedView t(d);
	TrackedRef ref = pinRef({t.child(u_inv2)->pins[0]});
	t.checkpoint({&ref});
	Wire *port = top->addWire("\\port");
	port->port_output = true;
	top->fixup_ports();
	top->connect(port, u_inv2->getPort(ID(A)));
	u_inv2->type = inv2->name;
	t.next({&ref});
	EXPECT_EQ(ref.pins, Pins{t.child(u_inv2)->pins[0]});
	EXPECT_TRUE(ref.loads.empty()); // the cell stays, see hasCutPinCell
}

TEST_F(NetProtectTest, plainBarrierOnACutWireIsPassed)
{
	TrackedView t(d);
	TrackedRef ref = pinRef({t.child(u_inv2)->pins[0]});
	t.checkpoint({&ref});
	Wire *behind = top->addWire("\\behind");
	top->addBarrier("\\user", u_inv2->getPort(ID(A)), behind);
	u_inv2->setPort(ID(A), behind);
	t.next({&ref});
	EXPECT_EQ(ref.pins, Pins{t.child(u_inv2)->pins[0]});
}

// Flatten copy takes the place of its scope, so it needs its own id
TEST_F(NetProtectTest, flattenCopyAtThePlaceOfItsScopeGetsItsOwnId)
{
	TrackedView t(d);
	TrackedRef first = pinRef({t.view->instance(i1, t.child(u_sub))->pins[0]});
	t.checkpoint({&first});
	Module *wrap = d->addModule("\\wrap");
	wrap->addCell("\\u_sub", "\\sub")->attributes = u_sub->attributes;
	top->addCell("\\u_w", "\\wrap");
	Cell *copy = top->addCell("$flatten\\u_w.u_sub", "\\sub");
	copy->attributes = u_sub->attributes;
	copy->set_string_attribute(ID::hdlname, "u_w u_sub");
	t.view = std::make_unique<NetView>(d);
	TrackedRef second = pinRef({t.view->instance(i1, t.child(copy))->pins[0]});
	t.checkpoint({&second});
	t.next({&second});
	EXPECT_EQ(second.pins, Pins{t.view->instance(i1, t.child(copy))->pins[0]});
}

// New reader barrier on a driver cut wire is no driver
TEST_F(NetProtectTest, barrierOfAReaderOnADriverCutWireIsNoDriver)
{
	TrackedView t(d);
	TrackedRef pin = pinRef({t.child(u_inv0)->pins[1]});
	TrackedRef cell{.kind = TrackedRef::Kind::Instance, .instances = {t.child(u_inv0)}};
	t.checkpoint({&pin, &cell});
	Wire *behind = top->addWire("\\behind");
	top->addBarrier("\\user", u_inv0->getPort(ID(Y)), behind);
	top->addCell("\\reader", ID(INV))->setPort(ID(A), behind);
	t.next({&pin, &cell});
	EXPECT_EQ(pin.pins, Pins{t.child(u_inv0)->pins[1]});
	expectKept(cell, t.child(u_inv0), false);
}

// opt_expr makes a gate a wire, the driver before it can have other loads
TEST_F(NetProtectTest, driverPinOfACellThatBecameAWireIsLost)
{
	Wire *between = top->addWire("\\between");
	Cell *before = top->addCell("\\before", ID(INV));
	before->setPort(ID(A), in);
	before->setPort(ID(Y), between);
	Cell *gate = top->addCell("\\gate", ID(INV));
	gate->setPort(ID(A), between);
	gate->setPort(ID(Y), top->addWire("\\after"));
	TrackedView t(d);
	TrackedRef ref = pinRef({t.child(gate)->pins[1]});
	t.checkpoint({&ref});
	top->connect(gate->getPort(ID(Y)), gate->getPort(ID(A)));
	top->remove(gate);
	t.next({&ref});
	EXPECT_TRUE(ref.gone);
	EXPECT_TRUE(ref.pins.empty());
	EXPECT_TRUE(ref.loads.empty());
}

TEST_F(NetProtectTest, initOfACutDriverMovesToTheCutWire)
{
	d0->attributes[ID::init] = State::S1;
	TrackedView t(d);
	TrackedRef ref = pinRef({t.child(u_inv0)->pins[1]});
	t.checkpoint({&ref});
	Wire *cut = u_inv0->getPort(ID(Y))[0].wire;
	EXPECT_NE(cut, d0);
	EXPECT_EQ(cut->attributes[ID::init], Const(State::S1));
	EXPECT_FALSE(d0->has_attribute(ID::init));
	IdString cut_name = cut->name;
	t.tracker.unprotect(d);
	EXPECT_EQ(d0->attributes[ID::init], Const(State::S1));
	EXPECT_EQ(top->wire(cut_name), nullptr); // unprotect drops the cut wire and its init
}

TEST_F(NetProtectTest, constantPassesAChainOfBarriers)
{
	Cell *load = top->addCell("\\load", ID(INV));
	load->setPort(ID(A), d0);
	TrackedView t(d);
	TrackedRef driver = pinRef({t.child(u_inv0)->pins[1]});
	TrackedRef input = pinRef({t.child(load)->pins[0]});
	t.checkpoint({&driver, &input});
	top->connect(detachPort(u_inv0, ID(Y), "\\dangling"), State::S0);
	t.next({&driver, &input});
	t.checkpoint({&driver, &input});
	EXPECT_EQ(barriersOf(top).size(), 1u); // at the driver input, see protectDriver
	EXPECT_EQ(load->getPort(ID(A)), SigSpec(State::S0));
}

// a load that a pass moved off its barrier stays itself, a driver is lost
TEST_F(NetProtectTest, pinMovedOffItsBarrier)
{
	TrackedView t(d);
	TrackedRef load = pinRef({t.child(u_inv2)->pins[0]});
	TrackedRef driver = pinRef({t.child(u_inv0)->pins[1]});
	t.checkpoint({&load, &driver});
	u_inv2->setPort(ID(A), in); // connect -port
	detachPort(u_inv0, ID(Y), "\\dangling");
	t.next({&load, &driver});
	EXPECT_EQ(load.pins, Pins{t.child(u_inv2)->pins[0]});
	EXPECT_TRUE(driver.gone);
}

// a retyped load off its barrier is lost, see isOwnPin
TEST_F(NetProtectTest, retypedLoadPinOffItsBarrierIsLost)
{
	TrackedView t(d);
	TrackedRef ref = pinRef({t.child(u_inv2)->pins[0]});
	t.checkpoint({&ref});
	u_inv2->type = inv2->name;
	u_inv2->setPort(ID(A), in);
	t.next({&ref});
	EXPECT_TRUE(ref.gone);
}

// abc -dff then insbuf, the ref moves behind the buffer
TEST_F(NetProtectTest, driverPinPassesANewBufferToTheNewDriver)
{
	TrackedView t(d);
	TrackedRef ref = pinRef({t.child(u_inv0)->pins[1]});
	t.checkpoint({&ref});
	Cell *new_driver = replaceWithBufferedDriver(top, u_inv0).first;
	t.next({&ref});
	EXPECT_EQ(ref.pins, Pins{t.child(new_driver)->findPin("Y", 0)});
}

// a map replaced the driver with buffers, the ref stays on the last one
TEST_F(NetProtectTest, driverPinReplacedByBuffersStaysOnTheLastBuffer)
{
	TrackedView t(d);
	TrackedRef ref = pinRef({t.child(u_inv0)->pins[1]});
	t.checkpoint({&ref});
	Wire *between = top->addWire("\\between");
	addBuffer(top, "\\first", u_inv0->getPort(ID(A)), between);
	Cell *last = addBuffer(top, "\\last", between, u_inv0->getPort(ID(Y)));
	top->remove(u_inv0);
	t.next({&ref});
	EXPECT_EQ(ref.pins, Pins{t.child(last)->findPin("Y", 0)});
}

// the new driver has another load, so the buffer stays the ref
TEST_F(NetProtectTest, driverPinStaysOnANewBufferWithOtherLoadsBehind)
{
	TrackedView t(d);
	TrackedRef ref = pinRef({t.child(u_inv0)->pins[1]});
	t.checkpoint({&ref});
	auto [new_driver, buffer] = replaceWithBufferedDriver(top, u_inv0);
	top->addCell("\\other", ID(INV))->setPort(ID(A), new_driver->getPort(ID(Y)));
	t.next({&ref});
	EXPECT_EQ(ref.pins, Pins{t.child(buffer)->findPin("Y", 0)});
}

YOSYS_NAMESPACE_END
