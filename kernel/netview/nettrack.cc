// checkpoint, CheckpointWriter protects each ref object, then anchors it
#include "kernel/netview/nettrack_internal.h"

#include <charconv>

YOSYS_NAMESPACE_BEGIN

NetTracker::NetTracker() : data_(std::make_unique<detail::TrackData>()) {}

NetTracker::~NetTracker() = default;

void NetTracker::checkpoint(NetView &view, const std::vector<TrackedRef *> &refs)
{
	log_assert(view.upToDate());
	// a cell keeps its id, design -load can bring back a cell of an older checkpoint
	*data_ = {};
	detail::removeOwnedKeeps(view.design());
	for (const auto &[module, barriers] : detail::barriersByModule(view.design()))
		detail::passConstants(module, barriers);
	detail::CheckpointWriter writer(view, *data_, refs);
	for (uint32_t ref_index = 0; ref_index < refs.size(); ref_index++)
		writer.write(ref_index, *refs[ref_index]);
	writer.setCutPorts();
	writer.sortAnchors();
	writer.dropUnusedIds();
	writer.setDepths();
	view.markUpToDate();
}

// None for a foreign value
std::optional<int> detail::idOf(const RTLIL::Const &value)
{
	if (!(value.flags & RTLIL::CONST_FLAG_STRING))
		return value.as_int() > 0 ? std::optional<int>(value.as_int()) : std::nullopt; // We write an int
	std::string token = value.decode_string();
	int id = 0;
	auto [end, error] = std::from_chars(token.data(), token.data() + token.size(), id);
	if (error != std::errc() || end != token.data() + token.size() || id <= 0)
		return std::nullopt;
	return id;
}

std::optional<int> detail::refIdOf(RTLIL::Design *design, const RTLIL::AttrObject *object)
{
	RTLIL::IdString attr = design->twines().find(detail::ref_attr);
	if (!object->has_attribute(attr))
		return std::nullopt;
	return detail::idOf(object->attributes.at(attr));
}

// hdlname levels at the last checkpoint
std::optional<int> detail::depthOf(RTLIL::Design *design, const RTLIL::AttrObject *object)
{
	RTLIL::IdString attr = design->twines().find(detail::depth_attr);
	if (!object->has_attribute(attr))
		return std::nullopt;
	return object->attributes.at(attr).as_int();
}

void detail::setRefId(RTLIL::Design *design, RTLIL::AttrObject *object, int id)
{
	RTLIL::IdString ref = design->twines().add(detail::ref_attr);
	object->attributes[ref] = RTLIL::Const(id);
}

int detail::TrackData::nextId(RTLIL::Design *design)
{
	last_id = std::max(last_id, detail::keySeed(design));
	log_assert(last_id < INT_MAX);
	return ++last_id;
}

int detail::CheckpointWriter::addAnchor(RTLIL::AttrObject *object, const Anchor &anchor)
{
	RTLIL::Design *design = view_.design();
	std::optional<int> id = detail::refIdOf(design, object);
	if (!id) {
		id = data_.nextId(design);
		detail::setRefId(design, object, *id);
	}
	data_.anchors_by_id.add(*id, anchor);
	anchored_.insert(object);
	return *id;
}

const detail::AnchorList &detail::TrackData::anchorsOf(RTLIL::Design *design, const RTLIL::AttrObject *object) const
{
	std::optional<int> id = detail::refIdOf(design, object);
	return id ? anchors_by_id.get(*id) : anchors_by_id.none;
}

// hash of the first design, fixed for the process, so the same commands give the same ids each run
int detail::keySeed(RTLIL::Design *design)
{
	static std::optional<int> seed;
	if (seed)
		return *seed;
	uint64_t hash = 0;
	for (RTLIL::Module *module : design->modules()) {
		hash += detail::designModuleHash(module);
		for (RTLIL::Cell *cell : module->cells())
			hash += detail::cellHash(cell);
	}
	seed = int(hash >> 34); // 30 bits, 2^30 keys stay free below INT_MAX
	return *seed;
}

void detail::CheckpointWriter::write(uint32_t ref_index, const TrackedRef &ref)
{
	for (const Netlist::Pin *pin : ref.pins)
		anchorPin(pin, ref_index, ref.keeps_reach);
	if (ref.kind == TrackedRef::Kind::Pin && ref.gone) {
		for (const Netlist::Pin *pin : ref.loads)
			anchorPin(pin, ref_index);
	}
	for (const Netlist::Instance *inst : ref.instances) {
		log_assert(!inst->isTop());
		protectCell(inst, ref_index);
		if (ref.keeps_reach && !inst->isLeaf()) {
			for (const Netlist::Pin *port : inst->pins)
				keepFeedthroughsBelow(port);
		}
		Anchor anchor = {
			.role = Anchor::Role::Cell,
			.ref_index = ref_index,
		};
		anchorIn(inst, inst->cell, anchor);
	}
	for (const Netlist::Net *net : ref.nets)
		anchorNet(net, ref_index);
}

void detail::CheckpointWriter::anchorNet(const Netlist::Net *net, uint32_t ref_index)
{
	// wire that names the net, none for a constant
	RTLIL::IdString wire_name = detail::escapedPortId(view_.design(), net->scope, net->name.wire);
	RTLIL::Wire *wire = net->scope->module->wire(wire_name);
	NetPlace place = {
		.scope = scope_paths_.at(net->scope->id),
		.on_port = !net->scope->isTop() && !net->boundary.empty(),
		.name = net->name,
	};
	data_.net_places_by_ref.add(ref_index, place);
	Anchor anchor = {
		.role = Anchor::Role::Net,
		.ref_index = ref_index,
		.net_place = GetSize(data_.net_places_by_ref.get(ref_index)) - 1,
	};
	if (wire != nullptr) {
		detail::ensureHdlname(wire);
		addAnchor(wire, anchor);
	}
	protectNet(net, ref_index);
}

detail::Anchor detail::pinAnchor(const Netlist::Pin *pin, uint32_t ref_index, Anchor::Role role)
{
	return {
		.role = role,
		.ref_index = ref_index,
		.port = pin->port().name,
		.bit = pin->bit,
		.hdl_index = pin->hdlIndex(),
	};
}

// a top port is found by its wire or name, a hierarchical pin by its barrier
// with no barrier by its instance and port name
void detail::CheckpointWriter::anchorPin(const Netlist::Pin *pin, uint32_t ref_index, bool keeps_reach)
{
	const Netlist::Instance *inst = pin->inst;
	Anchor anchor = detail::pinAnchor(pin, ref_index);
	if (inst->isTop()) {
		data_.top_ports_by_ref.add(ref_index, anchor);
		RTLIL::IdString wire_name = detail::escapedPortId(view_.design(), inst, pin->port().name);
		RTLIL::Wire *wire = inst->module->wire(wire_name);
		// a new id unless it has an anchor, a wire that design -load brings back then goes by its name
		if (!anchored_.count(wire))
			wire->attributes.erase(view_.design()->twines().find(detail::ref_attr));
		anchor.role = Anchor::Role::Port;
		addAnchor(wire, anchor);
		return;
	}
	if (!inst->isLeaf()) {
		keepCell(inst);
		if (keeps_reach)
			keepFeedthroughsBelow(pin);
	}
	bool cut = cutPin(pin, ref_index);
	if (cut && !inst->isLeaf())
		return;
	if (cut && pin->isDriver())
		protectDriver(pin, ref_index);
	if (cut && !pin->isDriver())
		protectLoad(pin, ref_index);
	if (cut) {
		anchor.role = Anchor::Role::CutPin;
		anchor.type = inst->type->name;
	}
	anchorIn(inst, inst->cell, anchor);
}

bool detail::isAtOrBelow(const Netlist::Instance *inst, const Netlist::Instance *scope)
{
	while (inst != nullptr && inst != scope)
		inst = inst->parent;
	return inst != nullptr;
}

// cell is of the instance or a barrier at it, both are in the parent scope
void detail::CheckpointWriter::anchorIn(const Netlist::Instance *inst, RTLIL::Cell *cell, Anchor anchor)
{
	detail::ensureHdlname(cell);
	// flatten gives no hdlname below a private scope
	for (const Netlist::Instance *above = inst->parent; !above->isTop(); above = above->parent) {
		if (!above->cell->name.isPublic())
			keepCell(above);
	}
	anchor.scope = scope_paths_.at(inst->parent->id);
	addAnchor(cell, anchor);
}

// For noteHits
void detail::CheckpointWriter::sortAnchors()
{
	for (auto &[id, anchors] : data_.anchors_by_id.data)
		std::ranges::stable_sort(anchors, {}, &Anchor::scope);
}

// Reset each checkpoint, a rename makes it stale
void detail::ensureHdlname(RTLIL::Cell *cell)
{
	detail::ensureHdlname(cell, cell->name.unescape());
}

void detail::ensureHdlname(RTLIL::Wire *wire)
{
	detail::ensureHdlname(wire, wire->name.unescape());
}

void detail::ensureHdlname(RTLIL::AttrObject *object, const std::string &name)
{
	if (object->get_string_attribute(ID::hdlname).find(' ') == std::string::npos)
		object->set_string_attribute(ID::hdlname, detail::flattenNames(name));
}

YOSYS_NAMESPACE_END
