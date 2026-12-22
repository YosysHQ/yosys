// barriers of NetTracker, see CheckpointWriter
#include "kernel/ffinit.h"
#include "kernel/netview/nettrack_internal.h"

YOSYS_NAMESPACE_BEGIN

void NetTracker::unprotect(RTLIL::Design *design)
{
	// The view sigmap tells which wire names each net
	dict<RTLIL::Module *, SigMap> view_sigmaps;
	for (RTLIL::Module *module : design->modules()) {
		SigMap &view = view_sigmaps[module];
		view.set(module);
		detail::addConnectAliases(module, view);
		detail::addBarrierAliases(module, view);
	}
	for (const auto &[module, barriers] : detail::barriersByModule(design)) {
		detail::moveInitsBack(module, barriers);
		for (RTLIL::Cell *barrier : barriers) {
			module->connect(barrier->getPort(ID::Y), barrier->getPort(ID::A));
			module->remove(barrier);
		}
	}
	detail::removeOwnedKeeps(design);
	RTLIL::IdString cut = design->twines().find(detail::cut_attr);
	for (RTLIL::Module *module : design->modules()) {
		if (module->processes.empty())
			detail::removeCutWires(module, cut, view_sigmaps.at(module)); // A process can read it
		for (RTLIL::Wire *wire : module->wires())
			wire->attributes.erase(cut);
	}
}

detail::CheckpointWriter::CheckpointWriter(const NetView &view, TrackData &data, const std::vector<TrackedRef *> &refs)
    : view_(view), data_(data)
{
	RTLIL::Design *design = view.design();
	// New ids stay above ids from another run
	detail::ObjectDepths objects = detail::idObjectDepths(design);
	for (const auto &[object, depth] : objects)
		TrackData::last_id = std::max(TrackData::last_id, *detail::refIdOf(design, object));
	reIdGrownObjects(objects);
	giveScopeIds();
	ObjectSet used;
	for (const TrackedRef *ref : refs)
		detail::addUsedObjects(*ref, used);
	makeIdsUnique(used);
	tracked_cells_ = detail::trackedCells(design);
	pool<RTLIL::Module *> modules;
	for (RTLIL::Cell *cell : tracked_cells_) {
		if (cell->type != ID($barrier))
			continue;
		barrier_by_cut_bit_[detail::cutBit(cell)] = cell;
		modules.insert(cell->module);
	}
	for (RTLIL::Module *module : modules)
		countCutUsers(module);
}

// A flatten copy gets its own id
void detail::CheckpointWriter::reIdGrownObjects(const detail::ObjectDepths &objects)
{
	RTLIL::Design *design = view_.design();
	for (const auto &[object, depth] : objects) {
		if (detail::depthOf(design, object).value_or(depth) != depth)
			detail::setRefId(design, object, data_.nextId(design));
	}
}

// Objects with an id and their hdlname levels
detail::ObjectDepths detail::idObjectDepths(RTLIL::Design *design)
{
	detail::ObjectDepths objects;
	for (RTLIL::Module *module : design->modules()) {
		for (RTLIL::Cell *cell : module->cells()) {
			if (detail::refIdOf(design, cell))
				objects.emplace_back(cell, GetSize(detail::hdlnameOf(cell)));
		}
		for (RTLIL::Wire *wire : module->wires()) {
			if (detail::refIdOf(design, wire))
				objects.emplace_back(wire, GetSize(detail::hdlnameOf(wire)));
		}
	}
	return objects;
}

std::vector<std::string> detail::hdlnameOf(const RTLIL::Cell *cell)
{
	return detail::hdlnameOf(cell, cell->name.unescape(), cell->name.isPublic());
}

std::vector<std::string> detail::hdlnameOf(const RTLIL::Wire *wire)
{
	return detail::hdlnameOf(wire, wire->name.unescape(), wire->name.isPublic());
}

// flatten puts dissolved scope names in front
std::vector<std::string> detail::hdlnameOf(const RTLIL::AttrObject *object, const std::string &name, bool is_public)
{
	std::vector<std::string> names = object->get_hdlname_attribute();
	if (names.empty() && is_public)
		names.push_back(name);
	return names;
}

// Read back by hopsOf
void detail::CheckpointWriter::setDepths()
{
	RTLIL::Design *design = view_.design();
	RTLIL::IdString attr = design->twines().add(detail::depth_attr);
	for (const auto &[object, depth] : detail::idObjectDepths(design))
		object->attributes[attr] = RTLIL::Const(depth);
}

// A new scope gets an id
void detail::CheckpointWriter::giveScopeIds()
{
	RTLIL::Design *design = view_.design();
	for (const Netlist::Instance &scope : view_.instances()) {
		if (scope.isLeaf() || scope.isTop())
			continue;
		detail::ensureHdlname(scope.cell);
		scope_cells_.insert(scope.cell);
		if (!detail::refIdOf(design, scope.cell))
			detail::setRefId(design, scope.cell, data_.nextId(design));
	}
}

// Unique ids per module give unique paths
void detail::CheckpointWriter::makeIdsUnique(const ObjectSet &used)
{
	pool<RTLIL::Module *> modules;
	for (const Netlist::Instance &scope : view_.instances()) {
		if (!scope.isLeaf())
			modules.insert(scope.module);
	}
	for (RTLIL::Module *module : modules)
		reIdSharedIds(module, used);
	notePaths();
}

// Instances come after their parent, see NetViewBuilder
void detail::CheckpointWriter::notePaths()
{
	scope_paths_.assign(view_.instances().size(), "");
	for (const Netlist::Instance &scope : view_.instances()) {
		if (!scope.isLeaf() && !scope.isTop())
			scope_paths_[scope.id] = scope_paths_[scope.parent->id] + std::to_string(*detail::refIdOf(view_.design(), scope.cell)) + ' ';
	}
}

// Twins get new ids, a single used one keeps its id
void detail::CheckpointWriter::reIdSharedIds(RTLIL::Module *module, const ObjectSet &used)
{
	std::vector<RTLIL::AttrObject *> objects;
	for (RTLIL::Cell *cell : module->cells())
		objects.push_back(cell);
	for (RTLIL::Wire *wire : module->wires())
		objects.push_back(wire);
	RTLIL::Design *design = view_.design();
	dict<int, ObjectSet> objects_by_id;
	for (RTLIL::AttrObject *object : objects) {
		if (std::optional<int> id = detail::refIdOf(design, object))
			objects_by_id[*id].insert(object);
	}
	for (const auto &[id, sharing] : objects_by_id) {
		if (sharing.size() < 2)
			continue;
		int used_count = 0;
		for (RTLIL::AttrObject *object : sharing)
			used_count += used.count(object);
		for (RTLIL::AttrObject *object : sharing) {
			if (used_count != 1 || !used.count(object))
				detail::setRefId(design, object, data_.nextId(design));
		}
	}
}

// Ref objects and the scope cells above them
void detail::addUsedObjects(const TrackedRef &ref, ObjectSet &used)
{
	for (const PinList *pins : {&ref.pins, &ref.loads}) {
		for (const Netlist::Pin *pin : *pins)
			detail::addUsedLevels(pin->inst, used);
	}
	for (const Netlist::Instance *inst : ref.instances)
		detail::addUsedLevels(inst, used);
	for (const Netlist::Net *net : ref.nets) {
		detail::addUsedLevels(net->scope, used);
		RTLIL::Module *module = net->scope->module;
		RTLIL::Wire *wire = module->wire(detail::escapedPortId(module->design, net->scope, net->name.wire));
		if (wire != nullptr)
			used.insert(wire);
	}
}

void detail::addUsedLevels(const Netlist::Instance *inst, ObjectSet &used)
{
	for (; !inst->isTop(); inst = inst->parent)
		used.insert(inst->cell);
}

// Scope cells keep ids, unanchored copies lose them
void detail::CheckpointWriter::dropUnusedIds()
{
	RTLIL::Design *design = view_.design();
	RTLIL::IdString ref = design->twines().find(detail::ref_attr);
	RTLIL::IdString depth = design->twines().find(detail::depth_attr);
	for (RTLIL::Cell *cell : tracked_cells_) {
		if (anchored_.count(cell) || scope_cells_.count(cell))
			continue;
		if (cell->type == ID($barrier))
			detail::setRefId(design, cell, data_.nextId(design));
		else
			cell->attributes.erase(ref);
		cell->attributes.erase(depth);
	}
}

// a pass can put more pins on a cut wire, see ensureBarrierAtPin
void detail::CheckpointWriter::countCutUsers(RTLIL::Module *module)
{
	SigMap sigmap(module);
	dict<RTLIL::SigBit, RTLIL::SigBit> cut_bit_by_root;
	for (RTLIL::Cell *cell : module->cells()) {
		if (cell->type == ID($barrier) && detail::refIdOf(module->design, cell))
			cut_bit_by_root[sigmap(detail::cutBit(cell))] = detail::cutBit(cell);
	}
	for (RTLIL::Cell *cell : module->cells()) {
		if (cell->type == ID($barrier))
			continue;
		for (const auto &[port, sig] : cell->connections()) {
			for (const RTLIL::SigBit &bit : sigmap(sig)) {
				if (cut_bit_by_root.count(bit))
					cut_users_[cut_bit_by_root.at(bit)]++;
			}
		}
	}
	// Users outside, see passPorts
	for (RTLIL::IdString port : module->ports) {
		for (const RTLIL::SigBit &bit : sigmap(module->wire(port))) {
			if (cut_bit_by_root.count(bit))
				cut_users_[cut_bit_by_root.at(bit)]++;
		}
	}
}

// first connected input of a driver stops opt_merge from merging a cell into it
void detail::CheckpointWriter::protectDriver(const Netlist::Pin *pin, uint32_t ref_index)
{
	for (const Netlist::Pin *input : pin->inst->pins) {
		if (input->dir() != RTLIL::PD_INPUT)
			continue;
		if (ensureBarrierAtPin(input, ref_index) != nullptr)
			break;
	}
}

// each output of a load gets a barrier too, so no pass folds later cells into a path around its pin
void detail::CheckpointWriter::protectLoad(const Netlist::Pin *pin, uint32_t ref_index)
{
	for (const Netlist::Pin *output : pin->inst->pins) {
		if (output->dir() == RTLIL::PD_OUTPUT)
			ensureBarrierAtPin(output, ref_index);
	}
}

// only place that makes a Barrier anchor, false if the pin gets no barrier
bool detail::CheckpointWriter::cutPin(const Netlist::Pin *pin, uint32_t ref_index)
{
	RTLIL::Cell *barrier = ensureBarrierAtPin(pin, ref_index);
	if (barrier == nullptr) {
		keepCell(pin->inst); // no barrier, else opt_merge or opt_clean could drop the cell
		return false;
	}
	Anchor anchor = {
		.role = Anchor::Role::Barrier,
		.ref_index = ref_index,
		.port = pin->port().name,
		.hier = !pin->inst->isLeaf(),
	};
	anchorIn(pin->inst, barrier, anchor);
	return true;
}

void detail::CheckpointWriter::keepCell(const Netlist::Instance *inst)
{
	RTLIL::IdString keep_attr = inst->isLeaf() ? ID::keep : ID::keep_hierarchy;
	detail::setOwnedAttribute(inst->cell, keep_attr);
	// and the scopes above, so its path stays
	for (const Netlist::Instance *above = inst->parent; !inst->isLeaf() && !above->isTop(); above = above->parent)
		detail::setOwnedAttribute(above->cell, ID::keep_hierarchy);
}

void detail::CheckpointWriter::protectCell(const Netlist::Instance *inst, uint32_t ref_index)
{
	keepCell(inst);
	if (!inst->isLeaf())
		return;
	for (const Netlist::Pin *pin : inst->pins)
		cutPin(pin, ref_index);
}

// anchors the leaf and top port drivers of the net
// flatten would join the net segments
void detail::CheckpointWriter::protectNet(const Netlist::Net *net, uint32_t ref_index)
{
	keepReach(net);
	for (const Netlist::Net *connected : detail::connectedNets(net)) {
		for (const Netlist::Pin *pin : connected->pins) {
			if (pin->inst->isLeaf() && pin->isDriver())
				anchorPin(pin, ref_index);
		}
		for (const Netlist::Pin *pin : connected->boundary) {
			if (pin->inst->isTop() && pin->isDriver())
				anchorPin(pin, ref_index);
		}
	}
}

void detail::CheckpointWriter::keepReach(const Netlist::Net *net)
{
	for (const Netlist::Net *connected : detail::connectedNets(net)) {
		if (!connected->scope->isTop())
			keepCell(connected->scope);
		for (const Netlist::Pin *pin : connected->pins) {
			if (!pin->inst->isLeaf())
				keepCell(pin->inst);
		}
	}
}

// stock OpenSTA does not walk out of a feedthrough scope below a scope pin
void detail::CheckpointWriter::keepFeedthroughsBelow(const Netlist::Pin *port)
{
	bool has_feedthrough = false;
	for (const Netlist::Net *net : detail::connectedNets(port->inner)) {
		if (!detail::isAtOrBelow(net->scope, port->inst) || net->boundary.size() < 2)
			continue;
		keepCell(net->scope);
		has_feedthrough = true;
	}
	if (!has_feedthrough)
		return;
	// stock reaches the inner net from above, then skips these
	for (const Netlist::Pin *pin : port->inner->pins) {
		if (!pin->inst->isLeaf())
			keepCell(pin->inst);
	}
}

// none for a constant, an unconnected pin and an inout pin, notes the wire bit at an inout pin
RTLIL::Cell *detail::CheckpointWriter::ensureBarrierAtPin(const Netlist::Pin *pin, uint32_t ref_index)
{
	RTLIL::Cell *cell = pin->inst->cell;
	RTLIL::IdString port = detail::escapedPortId(view_.design(), pin->inst, pin->port().name);
	if (!cell->hasPort(port) || pin->bit >= GetSize(cell->getPort(port)))
		return nullptr;
	RTLIL::SigSpec &sig = cut_ports_[{cell, port}];
	if (sig.empty())
		sig = cell->getPort(port);
	RTLIL::SigBit bit = sig[pin->bit];
	if (bit.wire == nullptr)
		return nullptr;
	if (pin->dir() == RTLIL::PD_INOUT) {
		data_.open_bits_by_ref.add(ref_index, {bit.wire->name.str(), bit.offset});
		return nullptr;
	}
	bool cut_on_a = pin->dir() == RTLIL::PD_OUTPUT; // a hierarchical output drives its net as a leaf driver does
	// a barrier whose cut wire has more pins stands for all of them, this pin gets its own
	RTLIL::Cell *existing = barrier_by_cut_bit_.at(bit, nullptr);
	bool same_side = existing != nullptr && detail::cutOnA(existing) == cut_on_a;
	bool one_user = cut_users_.at(bit, 1) == 1;
	if (same_side && one_user)
		return existing;
	RTLIL::Cell *barrier = createBarrierCell(cell->module, bit, cut_on_a);
	sig[pin->bit] = detail::cutBit(barrier);
	return barrier;
}

// runs after the last write, so a word port is set once for all its cut bits
void detail::CheckpointWriter::setCutPorts()
{
	for (const auto &[cell_port, sig] : cut_ports_) {
		const auto &[cell, port] = cell_port;
		cell->setPort(port, sig);
	}
	for (RTLIL::Module *module : new_barrier_modules_) {
		SigMap sigmap(module);
		FfInitVals initvals(&sigmap, module);
		initvals.move_barrier_inits(module);
	}
}

dict<RTLIL::Module *, std::vector<RTLIL::Cell *>> detail::barriersByModule(RTLIL::Design *design)
{
	dict<RTLIL::Module *, std::vector<RTLIL::Cell *>> barriers_by_module;
	for (RTLIL::Cell *cell : detail::trackedCells(design)) {
		if (cell->type == ID($barrier))
			barriers_by_module[cell->module].push_back(cell);
	}
	return barriers_by_module;
}

void detail::passConstants(RTLIL::Module *module, std::vector<RTLIL::Cell *> barriers)
{
	SigMap sigmap(module);
	dict<RTLIL::SigBit, RTLIL::SigBit> constant_by_root;
	// until no barrier passes, a barrier after a passed one sees its constant
	for (bool passed = true; passed;) {
		passed = false;
		std::vector<RTLIL::Cell *> left;
		for (RTLIL::Cell *barrier : barriers) {
			RTLIL::SigBit input = sigmap(barrier->getPort(ID::A)[0]);
			input = constant_by_root.at(input, input);
			if (input != RTLIL::State::S0 && input != RTLIL::State::S1) {
				left.push_back(barrier);
				continue;
			}
			RTLIL::SigBit output = barrier->getPort(ID::Y)[0];
			// an output root that is a constant already would rewrite every port on that constant
			if (sigmap(output).wire != nullptr)
				constant_by_root[sigmap(output)] = input;
			module->connect(output, input);
			module->remove(barrier);
			passed = true;
		}
		barriers = left;
	}
	detail::setPortBitsByRoot(module, sigmap, constant_by_root);
}

// Join cut bits so no cut wire names a net
void detail::removeCutWires(RTLIL::Module *module, RTLIL::IdString cut, const SigMap &view)
{
	dict<RTLIL::SigBit, RTLIL::SigBit> kept_by_cut;
	for (bool only_view_roots : {true, false}) {
		while (detail::joinCutBits(module, cut, view, only_view_roots, kept_by_cut)) {
		}
	}
	pool<RTLIL::Wire *> removed;
	for (auto &[bit, kept] : kept_by_cut) {
		kept = detail::keptBit(kept, kept_by_cut);
		if (bit.wire->width == 1)
			removed.insert(bit.wire);
	}
	detail::moveConnections(module, kept_by_cut);
	detail::moveCutInits(module, kept_by_cut);
	// A joined bit is its own root now
	detail::setPortBitsByRoot(module, SigMap(module), kept_by_cut);
	module->remove(removed);
}

// True when it joined a real wire or the view root
bool detail::joinCutBits(RTLIL::Module *module, RTLIL::IdString cut, const SigMap &view, bool only_view_roots,
			 dict<RTLIL::SigBit, RTLIL::SigBit> &kept_by_cut)
{
	bool joined = false;
	for (const auto &[lhs, rhs] : module->connections()) {
		for (int b = 0; b < GetSize(lhs); b++) {
			for (auto [bit, beside] : {std::pair(lhs[b], rhs[b]), std::pair(rhs[b], lhs[b])}) {
				bool is_free = detail::isCutBit(bit, cut) && !kept_by_cut.count(bit);
				RTLIL::SigBit kept = detail::keptBit(beside, kept_by_cut);
				bool is_view_root = view(kept) == kept;
				// A cut view root keeps the name
				bool keeps_name = !detail::isCutBit(kept, cut) || (is_view_root && kept != bit);
				if (!is_free || !keeps_name || (only_view_roots && !is_view_root))
					continue;
				kept_by_cut[bit] = beside;
				joined = true;
			}
		}
	}
	return joined;
}

bool detail::isCutBit(RTLIL::SigBit bit, RTLIL::IdString cut)
{
	return bit.wire != nullptr && bit.wire->port_id == 0 && bit.wire->get_bool_attribute(cut);
}

RTLIL::SigBit detail::keptBit(RTLIL::SigBit bit, const dict<RTLIL::SigBit, RTLIL::SigBit> &kept_by_cut)
{
	while (kept_by_cut.count(bit))
		bit = kept_by_cut.at(bit);
	return bit;
}

// Moved bits take their signal, self and constant joins go
void detail::moveConnections(RTLIL::Module *module, const dict<RTLIL::SigBit, RTLIL::SigBit> &signal_by_moved_bit)
{
	if (signal_by_moved_bit.empty())
		return;
	std::vector<RTLIL::SigSig> connections;
	for (const auto &[lhs, rhs] : module->connections()) {
		RTLIL::SigSpec new_lhs, new_rhs;
		for (int b = 0; b < GetSize(lhs); b++) {
			RTLIL::SigBit left = signal_by_moved_bit.at(lhs[b], lhs[b]);
			RTLIL::SigBit right = signal_by_moved_bit.at(rhs[b], rhs[b]);
			if (left.wire == nullptr)
				std::swap(left, right); // Constant drives the wire
			if (left == right || left.wire == nullptr)
				continue;
			new_lhs.append(left);
			new_rhs.append(right);
		}
		if (!new_lhs.empty())
			connections.emplace_back(new_lhs, new_rhs);
	}
	module->new_connections(connections);
}

// moveInitsBack only crosses one barrier
void detail::moveCutInits(RTLIL::Module *module, const dict<RTLIL::SigBit, RTLIL::SigBit> &signal_by_moved_bit)
{
	SigMap sigmap(module);
	FfInitVals initvals(&sigmap, module);
	for (const auto &[cut, signal] : signal_by_moved_bit) {
		RTLIL::State init = initvals(cut);
		if (init == RTLIL::State::Sx || signal.wire == nullptr)
			continue;
		initvals.remove_init(cut);
		initvals.set_init(signal, init);
	}
}

// sigmap is of the module before the barriers passed
void detail::setPortBitsByRoot(RTLIL::Module *module, const SigMap &sigmap, const dict<RTLIL::SigBit, RTLIL::SigBit> &bit_by_root)
{
	if (bit_by_root.empty())
		return;
	std::vector<std::tuple<RTLIL::Cell *, RTLIL::IdString, RTLIL::SigSpec>> new_ports;
	for (RTLIL::Cell *cell : module->cells()) {
		for (const auto &[port, sig] : cell->connections()) {
			RTLIL::SigSpec new_sig = sig;
			for (RTLIL::SigBit &bit : new_sig)
				bit = bit_by_root.at(sigmap(bit), bit);
			if (new_sig != sig)
				new_ports.emplace_back(cell, port, new_sig);
		}
	}
	for (const auto &[cell, port, sig] : new_ports)
		cell->setPort(port, sig);
}

// the init of a driver cut goes back to the wire after the cut, see setCutPorts
void detail::moveInitsBack(RTLIL::Module *module, const std::vector<RTLIL::Cell *> &barriers)
{
	SigMap sigmap(module);
	FfInitVals initvals(&sigmap, module);
	for (RTLIL::Cell *barrier : barriers) {
		if (!detail::cutOnA(barrier))
			continue;
		RTLIL::SigBit cut = detail::cutBit(barrier);
		RTLIL::State init = initvals(cut);
		if (init == RTLIL::State::Sx)
			continue;
		initvals.remove_init(cut);
		initvals.set_init(barrier->getPort(ID::Y)[0], init);
	}
}

RTLIL::Cell *detail::CheckpointWriter::createBarrierCell(RTLIL::Module *module, RTLIL::SigBit bit, bool cut_on_a)
{
	RTLIL::Design *design = view_.design();
	RTLIL::Wire *cut = module->addWire(NEW_ID);
	cut->set_bool_attribute(design->twines().add(detail::cut_attr));
	RTLIL::SigBit a = bit;
	RTLIL::SigBit y = cut;
	if (cut_on_a)
		std::swap(a, y);
	RTLIL::Cell *barrier = module->addBarrier(NEW_ID, a, y);
	barrier->set_bool_attribute(ID::keep);
	int id = data_.nextId(design);
	RTLIL::IdString ref = design->twines().add(detail::ref_attr);
	barrier->attributes[ref] = RTLIL::Const(id);
	RTLIL::IdString cut_side = design->twines().add(detail::cut_on_a_attr);
	barrier->set_bool_attribute(cut_side, cut_on_a);
	barrier_by_cut_bit_[cut] = barrier;
	new_barrier_modules_.insert(module);
	return barrier;
}

// the value notes that the tracker set attr, see removeOwnedKeeps
void detail::setOwnedAttribute(RTLIL::AttrObject *object, RTLIL::IdString attr)
{
	if (!object->get_bool_attribute(attr))
		object->attributes[attr] = detail::owned_keep;
}

void detail::removeOwnedKeeps(RTLIL::Design *design)
{
	for (RTLIL::Module *module : design->modules()) {
		for (RTLIL::Cell *cell : module->cells()) { // only a cell gets an owned keep
			if (cell->attributes.at(ID::keep, RTLIL::Const()) == detail::owned_keep)
				cell->attributes.erase(ID::keep);
			if (cell->attributes.at(ID::keep_hierarchy, RTLIL::Const()) == detail::owned_keep)
				cell->attributes.erase(ID::keep_hierarchy);
		}
	}
}

bool detail::cutOnA(const RTLIL::Cell *barrier)
{
	RTLIL::IdString cut_side = barrier->module->design->twines().find(detail::cut_on_a_attr);
	return barrier->get_bool_attribute(cut_side);
}

RTLIL::SigBit detail::cutBit(const RTLIL::Cell *barrier)
{
	RTLIL::IdString cut_port = detail::cutOnA(barrier) ? ID::A : ID::Y;
	return barrier->getPort(cut_port)[0];
}

std::vector<RTLIL::Cell *> detail::trackedCells(RTLIL::Design *design)
{
	std::vector<RTLIL::Cell *> cells;
	for (RTLIL::Module *module : design->modules()) {
		for (RTLIL::Cell *cell : module->cells()) {
			if (detail::refIdOf(design, cell))
				cells.push_back(cell);
		}
	}
	return cells;
}

YOSYS_NAMESPACE_END
