// resolve of NetTracker, see Resolver
#include "kernel/netview/nettrack_internal.h"
#include "kernel/scopeinfo.h"

YOSYS_NAMESPACE_BEGIN

void NetTracker::resolve(const NetView &view, const std::vector<TrackedRef *> &refs)
{
	if (refs.empty())
		return;
	detail::Resolver resolver(view, *data_);
	for (uint32_t ref_index = 0; ref_index < refs.size(); ref_index++)
		resolver.resolve(ref_index, *refs[ref_index]);
}

detail::Resolver::Resolver(const NetView &view, const TrackData &data) : view_(view), data_(data)
{
	scope_paths_.resize(view.instances().size());
	enterScope(view.top(), "");
	addStagedHits();
}

// A scope with no id is new and adds no level
void detail::Resolver::enterScope(const Netlist::Instance *scope, const std::string &path)
{
	scope_paths_[scope->id] = path;
	for (const Netlist::Instance *child : scope->children) {
		noteHits(scope, child->cell);
		if (child->isLeaf())
			continue;
		if (new_scopes_.count(scope->id) || !detail::refIdOf(view_.design(), child->cell))
			new_scopes_.insert(child->id);
		if (std::optional<std::string> level = levelOf(child->cell))
			enterScope(child, path + *level);
	}
	for (const RTLIL::Cell *cell : scope->module->cells()) {
		if (cell->type == ID($barrier))
			noteHits(scope, cell);
	}
	noteWires(scope);
}

// Ids a scope cell adds to the path
std::optional<std::string> detail::Resolver::levelOf(const RTLIL::Cell *scope_cell)
{
	RTLIL::Design *design = view_.design();
	std::vector<std::string> names = detail::hdlnameOf(scope_cell);
	std::optional<std::string> hops = hopsOf(scope_cell->module, names, detail::depthOf(design, scope_cell));
	std::optional<int> id = detail::refIdOf(design, scope_cell);
	if (!hops || !id)
		return hops; // New scope
	return *hops + std::to_string(*id) + ' ';
}

// Ids of scopes flatten dissolved, from their $scopeinfo
// None if it is missing or doubled
std::optional<std::string> detail::Resolver::hopsOf(RTLIL::Module *module, std::vector<std::string> names, std::optional<int> depth)
{
	if (depth && *depth < 1)
		return std::nullopt; // Not ours
	int grown = GetSize(names) - depth.value_or(1);
	if (grown <= 0)
		return "";
	names.resize(grown);
	const RTLIL::Cell *scopeinfo = scopeinfoAt(module, names);
	if (scopeinfo == nullptr)
		return std::nullopt;
	RTLIL::Design *design = view_.design();
	RTLIL::IdString depth_attr = design->twines().find(detail::depth_attr);
	std::optional<int> scope_depth;
	if (scopeinfo_has_attribute(scopeinfo, ScopeinfoAttrs::Cell, depth_attr))
		scope_depth = scopeinfo_get_attribute(scopeinfo, ScopeinfoAttrs::Cell, depth_attr).as_int();
	RTLIL::IdString ref_attr = design->twines().find(detail::ref_attr);
	std::optional<int> id = detail::idOf(scopeinfo_get_attribute(scopeinfo, ScopeinfoAttrs::Cell, ref_attr));
	std::optional<std::string> above = hopsOf(module, names, scope_depth);
	if (!above)
		return std::nullopt;
	if (!id)
		return above; // New scope
	return *above + std::to_string(*id) + ' ';
}

// None if two share the hdlname
const RTLIL::Cell *detail::Resolver::scopeinfoAt(RTLIL::Module *module, const std::vector<std::string> &names)
{
	auto [found, added] = scopeinfos_.emplace(module, dict<std::vector<std::string>, const RTLIL::Cell *>());
	dict<std::vector<std::string>, const RTLIL::Cell *> &by_names = found->second;
	if (added) {
		for (const RTLIL::Cell *cell : module->cells()) {
			if (cell->type != ID($scopeinfo) || cell->getParam(ID::TYPE).decode_string() != "module")
				continue;
			auto [at, first] = by_names.emplace(detail::hdlnameOf(cell), cell);
			if (!first)
				at->second = nullptr;
		}
	}
	return by_names.at(names, nullptr);
}

// An anchor at the path is a hit, twins both hit
void detail::Resolver::noteHits(const Netlist::Instance *scope, const RTLIL::Cell *cell)
{
	const AnchorList &anchors = data_.anchorsOf(view_.design(), cell);
	if (anchors.empty())
		return;
	std::vector<std::string> names = detail::hdlnameOf(cell);
	std::optional<std::string> hops = hopsOf(cell->module, names, detail::depthOf(view_.design(), cell));
	if (!hops)
		return;
	bool is_barrier = cell->type == ID($barrier);
	auto at_path = std::ranges::equal_range(anchors, *scope_paths_[scope->id] + *hops, {}, &Anchor::scope); // See sortAnchors
	for (const Anchor &anchor : at_path) {
		if ((anchor.role == Anchor::Role::Barrier) == is_barrier)
			staged_hits_.push_back({&anchor, scope, cell});
	}
}

// Below a new scope, a twin outside wins
void detail::Resolver::addStagedHits()
{
	pool<const Anchor *> hit_outside;
	for (const AnchorHit &hit : staged_hits_) {
		if (!new_scopes_.count(hit.scope->id))
			hit_outside.insert(hit.anchor);
	}
	for (const AnchorHit &hit : staged_hits_) {
		if (!new_scopes_.count(hit.scope->id) || !hit_outside.count(hit.anchor))
			addHit(hit);
	}
	for (const auto &[place, nets] : named_nets_in_new_scopes_.data) {
		const NetList &outside = named_nets_by_place_.get(place);
		if (std::ranges::count(outside, nullptr) == GetSize(outside))
			named_nets_by_place_.data[place] = nets;
	}
}

void detail::Resolver::addHit(const AnchorHit &hit)
{
	hits_by_ref_role_.add({hit.anchor->ref_index, hit.anchor->role}, hit);
	if (hit.anchor->role == Anchor::Role::CutPin)
		cut_pin_hits_by_inst_.add({hit.anchor->ref_index, view_.instance(hit.cell, hit.scope)}, hit);
}

void detail::Resolver::noteWires(const Netlist::Instance *scope)
{
	for (RTLIL::Wire *wire : scope->module->wires()) {
		for (const Anchor &anchor : data_.anchorsOf(view_.design(), wire)) {
			if (anchor.role == Anchor::Role::Net)
				noteNamedNet(scope, wire, anchor);
			if (anchor.role != Anchor::Role::Port || !scope->isTop() || wire->port_id == 0)
				continue;
			if (const Netlist::Pin *pin = scope->findPin(wire->name.unescape(), anchor.bit))
				port_pin_by_place_[{anchor.ref_index, anchor.port, anchor.bit}] = pin;
		}
	}
}

// net that each anchored wire at its old place names, or none, a net on a port only in its old scope
void detail::Resolver::noteNamedNet(const Netlist::Instance *scope, RTLIL::Wire *wire, const Anchor &anchor)
{
	const NetPlace &place = data_.net_places_by_ref.get(anchor.ref_index)[anchor.net_place];
	const std::string &path = *scope_paths_[scope->id];
	std::vector<std::string> names = detail::hdlnameOf(wire);
	std::optional<std::string> hops = hopsOf(scope->module, names, detail::depthOf(view_.design(), wire));
	bool at_old_place = hops && path + *hops == place.scope;
	bool left_port_scope = place.on_port && path != place.scope;
	if (!at_old_place || left_port_scope)
		return;
	// By bit, a rename can move the name
	int offset = wire->from_hdl_index(place.name.index);
	const Netlist::Net *named_net = nullptr;
	if (offset != INT_MIN)
		named_net = netAt(scope, RTLIL::SigBit(wire, offset));
	if (new_scopes_.count(scope->id))
		named_nets_in_new_scopes_.add(&place, named_net);
	else
		named_nets_by_place_.add(&place, named_net);
}

// Net of a wire bit, with view aliases
const Netlist::Net *detail::Resolver::netAt(const Netlist::Instance *scope, RTLIL::SigBit bit)
{
	auto [sigmap_it, added] = alias_sigmaps_.try_emplace(scope->module, scope->module);
	SigMap &sigmap = sigmap_it->second;
	if (added) {
		detail::addConnectAliases(scope->module, sigmap);
		detail::addBarrierAliases(scope->module, sigmap);
	}
	dict<RTLIL::SigBit, const Netlist::Net *> &nets = nets_by_scope_bit_[scope->id];
	if (nets.empty()) {
		for (const Netlist::Net *net : scope->nets) {
			if (net->name_bit.wire != nullptr)
				nets[sigmap(net->name_bit)] = net;
		}
	}
	return nets.at(sigmap(bit), nullptr);
}

void detail::Resolver::resolve(uint32_t ref_index, TrackedRef &ref)
{
	ref.loads.clear();
	switch (ref.kind) {
	case TrackedRef::Kind::Pin:
		ref.pins = resolvePin(ref_index);
		ref.gone = ref.pins.empty();
		for (const AnchorHit &hit : hits_by_ref_role_.get({ref_index, Anchor::Role::Barrier})) {
			if (ref.gone || wire_pin_refs_.count(ref_index))
				std::ranges::copy(loadsBehind(hit), std::back_inserter(ref.loads));
		}
		break;
	case TrackedRef::Kind::Instance:
		resolveInstance(ref_index, ref);
		break;
	case TrackedRef::Kind::Net:
		ref.nets = resolveNet(ref_index);
		ref.gone = ref.nets.empty();
		break;
	}
	ref.loads = detail::uniqueSorted(ref.loads);
}

// cell, else the cells between its barriers, else the loads behind them
void detail::Resolver::resolveInstance(uint32_t ref_index, TrackedRef &ref)
{
	ref.port_cuts.clear();
	bool has_wired_output = false;
	for (const AnchorHit &hit : hits_by_ref_role_.get({ref_index, Anchor::Role::Barrier})) {
		bool is_output = detail::cutOnA(hit.cell);
		PinList cut_side = cutPins(hit, WalkReach::AllLoads);
		ref.port_cuts.push_back({hit.anchor->port, is_output, cut_side});
		has_wired_output = has_wired_output || (is_output && isWiredOutput(hit, cut_side));
	}
	ref.instances.clear();
	for (const AnchorHit &hit : hits_by_ref_role_.get({ref_index, Anchor::Role::Cell}))
		ref.instances.push_back(view_.instance(hit.cell, hit.scope));
	bool has_id = !ref.instances.empty();
	InstanceList new_drivers = detail::newDrivers(ref);
	InstanceList between;
	if (!has_id || !new_drivers.empty())
		between = cellsBetween(ref_index, has_id);
	// the id holds while only the id cells feed the new drivers, see _TECHMAP_REPLACE_
	bool is_bypassed = !has_id || !isFedOnlyBy(new_drivers, ref.instances, between);
	// with no other cell between, the id stays
	ref.gone = !has_id || (is_bypassed && !detail::isAllBetween(between, ref.instances));
	if (ref.gone)
		ref.instances = between;
	ref.partial = !ref.instances.empty() && (has_wired_output || (is_bypassed && !detail::newDrivers(ref).empty()));
	bool has_inout_pins = !data_.open_bits_by_ref.get(ref_index).empty();
	bool is_wire = ref.gone && ref.instances.empty() && !has_inout_pins;
	for (const TrackedRef::PortCut &cut : ref.port_cuts) {
		if (is_wire && cut.is_output)
			ref.loads.insert(ref.loads.end(), cut.pins.begin(), cut.pins.end());
	}
}

// an old output with loads and no leaf driver is a wire, a constant is none
bool detail::Resolver::isWiredOutput(const AnchorHit &hit, const PinList &cut_side)
{
	RTLIL::SigBit cut_bit = walkerOf(hit.scope->module).sigmap(detail::cutBit(hit.cell));
	bool has_driver = std::ranges::any_of(cut_side, detail::isLeafDriver);
	return cut_bit.wire != nullptr && !has_driver && !cut_side.empty();
}

bool detail::isLeafDriver(const Netlist::Pin *pin)
{
	return pin->inst->isLeaf() && pin->isDriver();
}

// no input pin, so no path into it
bool detail::isTieCell(const Netlist::Instance *inst)
{
	auto first_input = std::ranges::find(inst->pins, RTLIL::PD_INPUT, &Netlist::Pin::dir);
	return inst->isLeaf() && first_input == inst->pins.end();
}

// leaf drivers of the old outputs that are not ref cells or tie cells
detail::InstanceList detail::newDrivers(const TrackedRef &ref)
{
	InstanceList drivers;
	for (const TrackedRef::PortCut &cut : ref.port_cuts) {
		for (const Netlist::Pin *pin : cut.pins) {
			bool is_new_driver = cut.is_output && detail::isLeafDriver(pin) && !detail::isBetween(pin->inst, ref.instances);
			if (is_new_driver && !detail::isTieCell(pin->inst))
				drivers.push_back(pin->inst);
		}
	}
	return drivers;
}

// each path into todo starts at cells and stays between
bool detail::Resolver::isFedOnlyBy(InstanceList todo, const InstanceList &cells, const InstanceList &between)
{
	pool<const Netlist::Instance *> seen(todo.begin(), todo.end());
	while (!todo.empty()) {
		const Netlist::Instance *at = todo.back();
		todo.pop_back();
		for (const Netlist::Pin *input : at->pins) {
			if (!queueDriversBetween(input, cells, between, seen, todo))
				return false;
		}
	}
	return true;
}

// queues the drivers that are between, false for one outside like a top input
bool detail::Resolver::queueDriversBetween(const Netlist::Pin *input, const InstanceList &cells, const InstanceList &between, pool<const Netlist::Instance *> &seen, InstanceList &todo)
{
	// only a driven input brings a path
	bool is_input = input->dir() == RTLIL::PD_INPUT;
	if (!is_input || input->net == nullptr || input->net->constant != Netlist::Net::Const::None)
		return true;
	for (const Netlist::Instance *driver : driverCells(input->net)) {
		if (detail::isBetween(driver, cells))
			continue;
		if (!detail::isBetween(driver, between))
			return false;
		if (seen.insert(driver).second)
			todo.push_back(driver);
	}
	return true;
}

// drivers over the hierarchy, the top for a top input, cached since many refs read a clock
const detail::InstanceList &detail::Resolver::driverCells(const Netlist::Net *net)
{
	if (driver_cells_by_net_.count(net) != 0)
		return driver_cells_by_net_.at(net);
	NetList connected_nets = detail::connectedNets(net);
	InstanceList drivers;
	for (const Netlist::Net *connected : connected_nets) {
		for (const std::vector<Netlist::Pin *> *pins : {&connected->boundary, &connected->pins}) {
			for (const Netlist::Pin *pin : *pins) {
				if (pin->isDriver() && !detail::isTieCell(pin->inst))
					drivers.push_back(pin->inst);
			}
		}
	}
	for (const Netlist::Net *connected : connected_nets)
		driver_cells_by_net_[connected] = drivers;
	return driver_cells_by_net_.at(net);
}

// at or below one of between, a scope holds its cells
bool detail::isBetween(const Netlist::Instance *inst, const InstanceList &between)
{
	for (const Netlist::Instance *cell : between) {
		if (detail::isAtOrBelow(inst, cell))
			return true;
	}
	return false;
}

bool detail::isAllBetween(const InstanceList &cells, const InstanceList &between)
{
	for (const Netlist::Instance *cell : cells) {
		if (!detail::isBetween(cell, between))
			return false;
	}
	return true;
}

// a leaf pin with a barrier resolves to its cut side, a lost barrier gives the pin of the anchored cell
detail::PinList detail::Resolver::resolvePin(uint32_t ref_index)
{
	const HitList &barrier_hits = hits_by_ref_role_.get({ref_index, Anchor::Role::Barrier});
	PinList pins = hitPins(ref_index, Anchor::Role::Pin);
	PinList cut_pins;
	for (const AnchorHit &hit : barrier_hits)
		std::ranges::copy(cutPins(hit), std::back_inserter(cut_pins));
	if (cut_pins.empty()) {
		// barrier gone, or a load moved off it, see isOwnPin
		// a driver that left its barrier is lost, see loadsBehind
		for (const Netlist::Pin *pin : hitPins(ref_index, Anchor::Role::CutPin)) {
			if (barrier_hits.empty() || (!pin->isDriver() && isOwnPin(ref_index, pin)))
				cut_pins.push_back(pin);
		}
	}
	std::ranges::copy(cut_pins, std::back_inserter(pins));
	for (const Anchor &named : data_.top_ports_by_ref.get(ref_index)) {
		const Netlist::Pin *pin = port_pin_by_place_.at({ref_index, named.port, named.bit}, nullptr);
		if (pin == nullptr)
			pin = detail::findPortPin(view_.top(), named); // by name when no wire has the anchor
		if (pin != nullptr)
			pins.push_back(pin);
	}
	return detail::uniqueSorted(pins);
}

detail::PinList detail::Resolver::hitPins(uint32_t ref_index, Anchor::Role role)
{
	PinList pins;
	for (const AnchorHit &hit : hits_by_ref_role_.get({ref_index, role})) {
		const Netlist::Instance *inst = view_.instance(hit.cell, hit.scope);
		if (const Netlist::Pin *pin = detail::findPortPin(inst, *hit.anchor))
			pins.push_back(pin);
	}
	return pins;
}

const Netlist::Pin *detail::findPortPin(const Netlist::Instance *inst, const Anchor &anchor)
{
	const Netlist::Pin *pin = inst->findPin(anchor.port, anchor.bit);
	if (pin != nullptr || inst->isLeaf())
		return pin;
	// splitnets -ports names a bit port[index]
	std::string bit_port = stringf("%s[%d]", anchor.port, anchor.hdl_index);
	return inst->findPin(bit_port, 0);
}

// leaf pins on the cut wire of the barrier, the cut side has the drivers of a driver pin, else the loads
detail::PinList detail::Resolver::cutPins(const AnchorHit &hit, WalkReach reach)
{
	bool cut_on_a = detail::cutOnA(hit.cell);
	WalkTarget target = cut_on_a ? WalkTarget::Drivers : WalkTarget::Loads;
	CutWalk walk = {
		.reach = reach,
		.stop_at_scope = hit.anchor->hier,
	};
	walk.passed.insert({hit.scope, hit.cell, 0});
	if (!addCutPins(hit.scope, detail::cutBit(hit.cell), target, walk))
		walk.pins.clear();
	else if (reach == WalkReach::CutSide)
		walk.pins = ownPins(hit, walk);
	bool wants_loads_behind = reach == WalkReach::AllLoads && cut_on_a;
	if (wants_loads_behind && walk.pins.empty())
		walk.pins = loadsBehind(hit); // cell became a wire
	return detail::uniqueSorted(walk.pins);
}

// Anchored pins on the cut wire, else all of them
detail::PinList detail::Resolver::ownPins(const AnchorHit &hit, const CutWalk &walk)
{
	PinList own;
	for (const Netlist::Pin *pin : walk.pins) {
		if (isOwnPin(hit.anchor->ref_index, pin))
			own.push_back(pin);
	}
	if (!own.empty())
		return own;
	if (walk.skipped_reader && !hit.anchor->hier)
		return {};
	// the anchored cell became a wire or a new buffer with no anchor, its loads take the paths, see addLeafPin
	if (walk.skipped_loads && !hit.anchor->hier && !hasCutPinCell(hit.anchor->ref_index, walk.pins))
		wire_pin_refs_.insert(hit.anchor->ref_index);
	return walk.pins;
}

bool detail::Resolver::hasCutPinCell(uint32_t ref_index, const PinList &pins)
{
	for (const Netlist::Pin *pin : pins) {
		if (!cut_pin_hits_by_inst_.get({ref_index, pin->inst}).empty())
			return true;
	}
	return false;
}

// A driver survives a retype, a load does not
bool detail::Resolver::isOwnPin(uint32_t ref_index, const Netlist::Pin *pin)
{
	for (const AnchorHit &hit : cut_pin_hits_by_inst_.get({ref_index, pin->inst})) {
		const Netlist::Pin *anchored = detail::findPortPin(pin->inst, *hit.anchor);
		if (pin->isDriver() && (anchored == nullptr || anchored == pin))
			return true;
		if (anchored == pin && pin->inst->type->name == hit.anchor->type)
			return true;
	}
	return false;
}

const ModWalker &detail::Resolver::walkerOf(RTLIL::Module *module)
{
	return mod_walkers_.try_emplace(module, module->design, module).first->second;
}

// a pass can put another kind of user on the wire
bool detail::Resolver::addCutPins(const Netlist::Instance *scope, RTLIL::SigBit bit, WalkTarget target, CutWalk &walk)
{
	const ModWalker &walker = walkerOf(scope->module);
	RTLIL::SigBit root = walker.sigmap(bit);
	if (!walk.seen.insert({scope, root}).second)
		return true;
	if (!passPorts(scope, root, target, walk))
		return false;
	pool<PortBit> users;
	walker.get_drivers(users, root);
	walker.get_consumers(users, root);
	for (const PortBit &at : users) {
		if (!walk.passed.count({scope, at.cell, at.offset}) && !addUserPins(scope, at, target, walk))
			return false;
	}
	return true;
}

// an output port on the wire has loads outside the scope, an input port has a driver there
bool detail::Resolver::passPorts(const Netlist::Instance *scope, RTLIL::SigBit root, WalkTarget target, CutWalk &walk)
{
	const ModWalker &walker = walkerOf(scope->module);
	bool on_output = walker.signal_outputs.count(root);
	bool on_input = walker.signal_inputs.count(root);
	bool to_loads = target == WalkTarget::Loads;
	bool all_loads = walk.reach == WalkReach::AllLoads;
	// submod can move a barrier into a scope below its driver
	bool driver_above = !to_loads && !scope->isTop();
	bool leaves_scope = to_loads ? on_output : on_input;
	if (!all_loads && !driver_above && leaves_scope) {
		// a second driver fails, an outside load is noted, see ownPins
		walk.skipped_loads |= to_loads;
		return to_loads;
	}
	if (all_loads && on_output && !addPinsAbove(scope, root, WalkTarget::Loads, walk))
		return false;
	if (driver_above && on_input)
		return addPinsAbove(scope, root, target, walk);
	return true;
}

bool detail::Resolver::addUserPins(const Netlist::Instance *scope, const PortBit &at, WalkTarget target, CutWalk &walk)
{
	const Netlist::Instance *inst = view_.instance(at.cell, scope);
	if (inst != nullptr && walk.exit_ports.count({inst, at.port, at.offset}))
		return true;
	// A reader is no driver
	if (target == WalkTarget::Drivers && isReader(inst, at)) {
		walk.skipped_reader = true;
		return true;
	}
	if (at.cell->type == ID($barrier))
		return passBarrier(scope, at, target, walk);
	if (at.cell->type == ID($input_port))
		return true;
	if (inst == nullptr)
		return false;
	std::string port_name = RTLIL::PooledName(at.cell->module, at.port).unescape();
	const Netlist::Pin *pin = inst->findPin(port_name, at.offset);
	if (!inst->isLeaf() && !walk.stop_at_scope)
		return addPinsBelow(inst, at, target, walk);
	if (pin == nullptr)
		return false;
	if (inst->isLeaf())
		return addLeafPin(pin, at, target, walk);
	walk.pins.push_back(pin);
	return true;
}

// Barrier A or a view input pin
bool detail::Resolver::isReader(const Netlist::Instance *inst, const PortBit &at) const
{
	if (at.cell->type == ID($barrier))
		return at.port == ID::A;
	if (inst == nullptr)
		return false;
	const Netlist::Pin *pin = inst->findPin(RTLIL::PooledName(at.cell->module, at.port).unescape(), at.offset);
	return pin != nullptr && pin->dir() == RTLIL::PD_INPUT;
}

bool detail::Resolver::passBarrier(const Netlist::Instance *scope, const PortBit &at, WalkTarget target, CutWalk &walk)
{
	if (target == WalkTarget::Drivers)
		return false; // a pass joined the cut wire with another signal
	if (at.port != ID::A)
		return true; // on its Y the barrier is behind the walk
	// a barrier with anchors hides the loads behind it, their refs find them, see ownPins
	bool stops_at_anchors = walk.reach == WalkReach::CutSide;
	if (stops_at_anchors && !data_.anchorsOf(view_.design(), at.cell).empty()) {
		walk.skipped_loads = true;
		return true;
	}
	return passCell(scope, at, target, walk);
}

// insbuf puts a buffer with no anchor on the cut wire, toward the drivers a new buffer can be the new driver
bool detail::Resolver::addLeafPin(const Netlist::Pin *pin, const PortBit &at, WalkTarget target, CutWalk &walk)
{
	bool to_loads = target == WalkTarget::Loads;
	if (pin->dir() != RTLIL::PD_INOUT && pin->isDriver() == to_loads)
		return false;
	bool is_new_buffer = pin->inst->type->is_buffer && data_.anchorsOf(view_.design(), at.cell).empty();
	if (is_new_buffer && (to_loads || walk.behind_buffer))
		return passCell(pin->inst->parent, at, target, walk);
	if (is_new_buffer && passDriverBuffer(pin, at, walk))
		return true;
	walk.pins.push_back(pin);
	return true;
}

// false if the buffer stays the driver
bool detail::Resolver::passDriverBuffer(const Netlist::Pin *pin, const PortBit &at, CutWalk &walk)
{
	CutWalk behind = walk;
	behind.behind_buffer = true; // buffers further behind just pass
	behind.skipped_reader = false;
	bool passed = passCell(pin->inst->parent, at, WalkTarget::Drivers, behind);
	bool found_pins = behind.pins.size() > walk.pins.size();
	// else the buffer stays, the driver behind may have other loads
	if (!passed || !found_pins || behind.skipped_reader)
		return false;
	behind.behind_buffer = false;
	behind.skipped_reader = walk.skipped_reader;
	walk = std::move(behind);
	return true;
}

bool detail::Resolver::passCell(const Netlist::Instance *scope, const PortBit &at, WalkTarget target, CutWalk &walk)
{
	walk.passed.insert({scope, at.cell, at.offset});
	int width = GetSize(at.cell->getPort(at.port));
	for (const auto &[port, sig] : at.cell->connections()) {
		bool is_other_port = port != at.port && GetSize(sig) == width;
		if (is_other_port && !addCutPins(scope, sig[at.offset], target, walk))
			return false;
	}
	return true;
}

bool detail::Resolver::addPinsAbove(const Netlist::Instance *scope, RTLIL::SigBit root, WalkTarget target,
                                    CutWalk &walk)
{
	const ModWalker &walker = walkerOf(scope->module);
	for (RTLIL::IdString port : scope->module->ports) {
		RTLIL::Wire *wire = scope->module->wire(port);
		bool faces_target = target == WalkTarget::Loads ? wire->port_output : wire->port_input;
		for (int bit = 0; faces_target && bit < wire->width; bit++) {
			if (walker.sigmap(RTLIL::SigBit(wire, bit)) != root)
				continue;
			const Netlist::Pin *pin = scope->findPin(wire->name.unescape(), bit);
			if (scope->isTop() && pin != nullptr)
				walk.pins.push_back(pin);
			if (scope->isTop() || !scope->cell->hasPort(wire->name))
				continue;
			const RTLIL::SigSpec &outside_port = scope->cell->getPort(wire->name);
			if (bit >= GetSize(outside_port))
				continue;
			RTLIL::SigBit outside = outside_port[bit];
			walk.exit_ports.insert({scope, wire->name, bit});
			if (!addCutPins(scope->parent, outside, target, walk))
				return false;
		}
	}
	return true;
}

// submod can put a driver behind an output
bool detail::Resolver::addPinsBelow(const Netlist::Instance *inst, const PortBit &at, WalkTarget target, CutWalk &walk)
{
	bool all_loads = walk.reach == WalkReach::AllLoads;
	RTLIL::Wire *wire = inst->module->wire(at.port);
	if (wire == nullptr || at.offset >= wire->width)
		return all_loads;
	RTLIL::SigBit inside(wire, at.offset);
	bool takes_loads = target == WalkTarget::Loads || all_loads;
	if (wire->port_input && takes_loads)
		return addCutPins(inst, inside, WalkTarget::Loads, walk);
	if (wire->port_output && target == WalkTarget::Drivers)
		return addCutPins(inst, inside, WalkTarget::Drivers, walk);
	return all_loads;
}

// an inout pin has no barrier, its old net ends the new logic, none when a pass removed that net
detail::InstanceList detail::Resolver::cellsBetween(uint32_t ref_index, bool has_id)
{
	const HitList &hits = hits_by_ref_role_.get({ref_index, Anchor::Role::Barrier});
	if (hits.empty())
		return {};
	const Netlist::Instance *scope = hits[0].scope;
	const ModWalker &walker = walkerOf(scope->module);
	pool<RTLIL::SigBit> ends;
	for (const auto &[wire_name, offset] : data_.open_bits_by_ref.get(ref_index)) {
		RTLIL::Wire *wire = scope->module->wire(wire_name);
		if (wire == nullptr || offset >= wire->width)
			return {};
		ends.insert(walker.sigmap(RTLIL::SigBit(wire, offset)));
	}
	return cellsUpTo(hits, ends, has_id);
}

// cells on a path from an input cut wire to an output cut wire, a new cell can read a signal of other logic
// with cuts on one side or an inout pin there is no such path, a path of one direction is then enough
// a cell with its id needs no stand-in, it would take in the cone of other logic
detail::InstanceList detail::Resolver::cellsUpTo(const HitList &hits, const pool<RTLIL::SigBit> &ends, bool has_id)
{
	const Netlist::Instance *scope = hits[0].scope;
	size_t output_cuts = std::ranges::count_if(hits, detail::cutOnA, &AnchorHit::cell);
	bool one_direction = !has_id && (output_cuts == 0 || output_cuts == hits.size() || !ends.empty());
	CellSet after_inputs = cellsToward(hits, ends, WalkTarget::Loads);
	CellSet before_outputs = cellsToward(hits, ends, WalkTarget::Drivers);
	if (one_direction)
		after_inputs.insert(before_outputs.begin(), before_outputs.end());
	InstanceList cells;
	for (const RTLIL::Cell *cell : after_inputs) {
		const Netlist::Instance *inst = view_.instance(cell, scope);
		if (inst != nullptr && (one_direction || before_outputs.count(cell)))
			cells.push_back(inst);
	}
	return detail::uniqueSorted(cells);
}

// cells behind the input cut wires toward the loads, or behind the output cut wires toward the drivers
// a barrier or an end stops the walk
detail::CellSet detail::Resolver::cellsToward(const HitList &hits, const pool<RTLIL::SigBit> &ends, WalkTarget target)
{
	const ModWalker &walker = walkerOf(hits[0].scope->module);
	bool to_loads = target == WalkTarget::Loads;
	const auto &users_by_bit = to_loads ? walker.signal_consumers : walker.signal_drivers;
	const auto &next_bits_by_cell = to_loads ? walker.cell_outputs : walker.cell_inputs;
	std::vector<RTLIL::SigBit> todo;
	for (const AnchorHit &hit : hits) {
		if (detail::cutOnA(hit.cell) != to_loads)
			todo.push_back(detail::cutBit(hit.cell));
	}
	CellSet cells;
	while (!todo.empty()) {
		RTLIL::SigBit root = walker.sigmap(todo.back());
		todo.pop_back();
		auto users = users_by_bit.find(root);
		if (ends.count(root) || users == users_by_bit.end())
			continue;
		for (const PortBit &at : users->second) {
			if (at.cell->type == ID($barrier) || !cells.insert(at.cell).second)
				continue;
			auto next_bits = next_bits_by_cell.find(at.cell);
			if (next_bits != next_bits_by_cell.end())
				todo.insert(todo.end(), next_bits->second.begin(), next_bits->second.end());
		}
	}
	return cells;
}

// each path through the old cell goes into a load behind one of its output barriers
detail::PinList detail::Resolver::loadsBehind(const AnchorHit &hit)
{
	// a deleted cell drives nothing, a constant is a cell that a pass removed, a barrier at a load drives its cut wire
	const ModWalker &walker = walkerOf(hit.scope->module);
	RTLIL::SigBit cut = walker.sigmap(detail::cutBit(hit.cell));
	if (cut.wire != nullptr && !walker.has_drivers(RTLIL::SigSpec(cut)))
		return {};
	CutWalk walk = {.reach = WalkReach::AllLoads};
	walk.passed.insert({hit.scope, hit.cell, 0});
	if (!addCutPins(hit.scope, hit.cell->getPort(ID::Y)[0], WalkTarget::Loads, walk))
		return {};
	return walk.pins;
}

// nets at the anchored driver pins, else the one net that the anchored wire names
// a pass can move a driver to another net, so a named net with a load takes only its own drivers
detail::NetList detail::Resolver::resolveNet(uint32_t ref_index)
{
	NetList nets;
	PinList drivers = resolvePin(ref_index);
	for (const NetPlace &place : data_.net_places_by_ref.get(ref_index))
		addNetsAt(place, drivers, nets);
	return detail::uniqueSorted(nets);
}

void detail::Resolver::addNetsAt(const NetPlace &place, const PinList &drivers, NetList &nets) const
{
	const NetList &named = named_nets_by_place_.get(&place);
	const Netlist::Net *named_net = named.size() == 1 ? named[0] : nullptr; // two wires with the id are twins
	if (named.empty())
		named_net = netNamedAt(place); // splitnets drops the id
	// a named net with no load is a dead stub of insbuf, each driver then tells the net
	bool has_load = false;
	if (named_net != nullptr) {
		bool only_drivers = std::ranges::all_of(named_net->pins, &Netlist::Pin::isDriver);
		has_load = !only_drivers || !named_net->boundary.empty();
	}
	size_t found = nets.size();
	for (const Netlist::Pin *pin : drivers) {
		if (!pin->isDriver())
			continue; // only a driver tells the net
		const Netlist::Net *pin_net = pin->inst->isTop() ? pin->inner : pin->net;
		const Netlist::Net *net = netInScope(pin_net, place, named_net);
		bool is_own_driver = !has_load || net == named_net;
		if (net != nullptr && is_own_driver)
			nets.push_back(net);
	}
	// insbuf can leave the wire on a dead stub, so it finds the net only when no driver does
	if (nets.size() == found && named_net != nullptr)
		nets.push_back(named_net);
}

// Net by old name, or its splitnets bit name
const Netlist::Net *detail::Resolver::netNamedAt(const NetPlace &place) const
{
	std::string split_name = stringf("%s[%d]", place.name.wire, place.name.index);
	for (const Netlist::Instance &scope : view_.instances()) {
		const std::optional<std::string> &path = scope_paths_[scope.id];
		if (!path || *path != place.scope || new_scopes_.count(scope.id))
			continue; // Can be copies
		for (const Netlist::Net *net : scope.nets) {
			bool is_split_bit = net->name.scalar && !place.name.scalar && net->name.wire == split_name;
			if (net->name == place.name || is_split_bit)
				return net;
		}
	}
	return nullptr;
}

// Deepest connected net at or above the old place
const Netlist::Net *detail::Resolver::netInScope(const Netlist::Net *net, const NetPlace &old, const Netlist::Net *named_net) const
{
	// On a tie, the parent had the net
	using NetsDeepestFirst = std::map<std::pair<int, int>, NetList, std::greater<std::pair<int, int>>>;
	NetsDeepestFirst found_by_depth;
	for (const Netlist::Net *connected : detail::connectedNets(net)) {
		const std::optional<std::string> &now = scope_paths_[connected->scope->id];
		if (!now)
			continue;
		bool left_port_scope = old.on_port && *now != old.scope;
		if (left_port_scope || !old.scope.starts_with(*now))
			continue;
		int levels = 0;
		for (const Netlist::Instance *above = connected->scope; !above->isTop(); above = above->parent)
			levels++;
		found_by_depth[{GetSize(*now), -levels}].push_back(connected);
	}
	// a feedthrough module joins several nets of one scope, the name tells them apart, else the next scope has it
	for (const auto &[depth, found] : found_by_depth) {
		for (const Netlist::Net *candidate : found) {
			if (found.size() == 1 || candidate == named_net || candidate->name == old.name)
				return candidate;
		}
	}
	return nullptr;
}

YOSYS_NAMESPACE_END
