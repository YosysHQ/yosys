#ifndef NETTRACK_INTERNAL_H
#define NETTRACK_INTERNAL_H

#include "kernel/modtools.h"
#include "kernel/netview/nettrack.h"
#include "kernel/netview/netview_internal.h"

#include <optional>

YOSYS_NAMESPACE_BEGIN

namespace detail
{

constexpr std::string_view ref_attr = "\\netview_ref";        // id of a cell, wire or $barrier
constexpr std::string_view depth_attr = "\\netview_depth";    // hdlname levels at the last checkpoint
constexpr std::string_view cut_on_a_attr = "\\netview_cut_a"; // $barrier at a driver, cut wire on A

using Netlist::InstanceList;
using Netlist::NetList;
using Netlist::PinList;
using PortBit = ModWalker::PortBit;
using CellSet = pool<const RTLIL::Cell *>;
using CellBitInScope = std::tuple<const Netlist::Instance *, const RTLIL::Cell *, int>;
using BitInScope = std::pair<const Netlist::Instance *, RTLIL::SigBit>;
using ScopePortBit = std::tuple<const Netlist::Instance *, RTLIL::IdString, int>;
using CellPort = std::pair<RTLIL::Cell *, RTLIL::IdString>;
using WireBitName = std::pair<std::string, int>; // wire name and offset

template <typename K, typename V> struct ListMap {
	void add(const K &key, V value) { data[key].push_back(value); }
	const std::vector<V> &get(const K &key) const { return data.at(key, none); }
	dict<K, std::vector<V>> data;
	std::vector<V> none;
};

// where an object was at checkpoint, found by its id
struct Anchor {
	enum class Role : uint8_t {
		Pin,     // leaf or scope pin, no barrier
		CutPin,  // leaf pin with barrier, for when the barrier is gone or a load left it
		Cell,    // cell of an instance ref
		Barrier, // barrier at a ref pin or at a pin of a ref cell
		Port,    // wire of a top port
		Net      // wire that names a net
	};

	Role role;
	uint32_t ref_index;     // same in checkpoint and resolve
	std::string scope = {}; // path of the scope above, none for a wire
	std::string port = {};
	int bit = 0;
	int hdl_index = 0; // declared index of the pin bit
	int net_place = 0; // Net only, index of its NetPlace
	bool hier = false; // Barrier of a hierarchical pin
	std::string type = {}; // CutPin only, techmap can change it
};
using AnchorList = std::vector<Anchor>;

// where a net of a net ref was at checkpoint
struct NetPlace {
	std::string scope;    // its path
	bool on_port = false; // flatten joins it with the net above
	Netlist::NetName name;
};

// what the last checkpoint knows, see NetTracker::checkpoint
struct TrackData {
	static inline int last_id = 0; // process wide, keySeed keeps ids of another yosys run apart

	ListMap<int, Anchor> anchors_by_id;         // each list sorted by scope, see sortAnchors
	ListMap<uint32_t, Anchor> top_ports_by_ref; // a top pin is also found by port name
	ListMap<uint32_t, NetPlace> net_places_by_ref;
	ListMap<uint32_t, WireBitName> open_bits_by_ref; // at each inout pin of a cell ref, no barrier there
	int nextId(RTLIL::Design *design);
	const AnchorList &anchorsOf(RTLIL::Design *design, const RTLIL::AttrObject *object) const;
};

using ObjectSet = pool<RTLIL::AttrObject *>;
using ObjectDepths = std::vector<std::pair<RTLIL::AttrObject *, int>>; // object and hdlname levels

// puts a $barrier at each pin of a ref, it cuts the pin off its net with a cut wire
struct CheckpointWriter {
	// Unique ids for flatten copies, new scopes and twins
	CheckpointWriter(const NetView &view, TrackData &data, const std::vector<TrackedRef *> &refs);
	// ctor -> write each ref -> setCutPorts -> sortAnchors -> dropUnusedIds -> setDepths
	void write(uint32_t ref_index, const TrackedRef &ref);
	void setCutPorts();
	void sortAnchors();
	void dropUnusedIds();
	void setDepths();
private:
	void reIdGrownObjects(const ObjectDepths &objects);
	void giveScopeIds();
	void makeIdsUnique(const ObjectSet &used);
	void notePaths();
	void reIdSharedIds(RTLIL::Module *module, const ObjectSet &used);
	int addAnchor(RTLIL::AttrObject *object, const Anchor &anchor);
	void anchorPin(const Netlist::Pin *pin, uint32_t ref_index, bool keeps_reach = false);
	void anchorNet(const Netlist::Net *net, uint32_t ref_index);
	void anchorIn(const Netlist::Instance *inst, RTLIL::Cell *cell, Anchor anchor);
	void countCutUsers(RTLIL::Module *module);
	void protectDriver(const Netlist::Pin *pin, uint32_t ref_index);
	void protectLoad(const Netlist::Pin *pin, uint32_t ref_index);
	bool cutPin(const Netlist::Pin *pin, uint32_t ref_index);
	void keepCell(const Netlist::Instance *inst);
	void protectCell(const Netlist::Instance *inst, uint32_t ref_index);
	void protectNet(const Netlist::Net *net, uint32_t ref_index);
	void keepReach(const Netlist::Net *net);
	void keepFeedthroughsBelow(const Netlist::Pin *port);
	RTLIL::Cell *ensureBarrierAtPin(const Netlist::Pin *pin, uint32_t ref_index);
	RTLIL::Cell *createBarrierCell(RTLIL::Module *module, RTLIL::SigBit bit, bool cut_on_a);
	const NetView &view_;
	TrackData &data_;
	dict<RTLIL::SigBit, RTLIL::Cell *> barrier_by_cut_bit_;
	dict<CellPort, RTLIL::SigSpec> cut_ports_; // new signal of each port with a cut bit
	dict<RTLIL::SigBit, int> cut_users_;       // cell pins on each cut bit
	std::vector<RTLIL::Cell *> tracked_cells_; // had an id before the checkpoint
	pool<RTLIL::Module *> new_barrier_modules_;
	pool<const RTLIL::AttrObject *> anchored_;
	pool<const RTLIL::AttrObject *> scope_cells_;
	std::vector<std::string> scope_paths_; // by instance id
};

enum class WalkTarget : uint8_t { Drivers, Loads }; // pins a walk along a cut wire looks for

enum class WalkReach : uint8_t {
	CutSide, // stops at a barrier with anchors, fails on a load outside the scope or a driver outside the top
	AllLoads // passes both, a top output is a load
};

struct CutWalk {
	WalkReach reach = WalkReach::CutSide;
	bool stop_at_scope = false;  // a scope on the wire gives its pin, no walk below
	pool<CellBitInScope> passed; // barriers and buffers, per bit
	pool<BitInScope> seen;
	pool<ScopePortBit> exit_ports; // walk went up through them
	PinList pins;
	bool skipped_reader = false; // a reader on the cut wire of a driver, see ownPins
	bool skipped_loads = false;  // a port or another barrier hides loads on the cut wire of a load, see ownPins
	bool behind_buffer = false;  // see passDriverBuffer
};

struct AnchorHit {
	const Anchor *anchor;
	const Netlist::Instance *scope; // holds the cell
	const RTLIL::Cell *cell;        // of the instance, or the barrier
};
using HitList = std::vector<AnchorHit>;

// finds the anchors in the view in build order, turns the hits of each ref into objects
struct Resolver {
	Resolver(const NetView &view, const TrackData &data);
	void resolve(uint32_t ref_index, TrackedRef &ref);
private:
	using PortPlace = std::tuple<uint32_t, std::string, int>; // ref, port name and bit of the checkpoint

	void enterScope(const Netlist::Instance *scope, const std::string &path);
	std::optional<std::string> levelOf(const RTLIL::Cell *scope_cell);
	std::optional<std::string> hopsOf(RTLIL::Module *module, std::vector<std::string> names, std::optional<int> depth);
	const RTLIL::Cell *scopeinfoAt(RTLIL::Module *module, const std::vector<std::string> &names);
	void noteHits(const Netlist::Instance *scope, const RTLIL::Cell *cell);
	void addStagedHits();
	void addHit(const AnchorHit &hit);
	void noteWires(const Netlist::Instance *scope);
	void noteNamedNet(const Netlist::Instance *scope, RTLIL::Wire *wire, const Anchor &anchor);
	const Netlist::Net *netAt(const Netlist::Instance *scope, RTLIL::SigBit bit);

	void resolveInstance(uint32_t ref_index, TrackedRef &ref);
	PinList resolvePin(uint32_t ref_index);
	PinList hitPins(uint32_t ref_index, Anchor::Role role);
	PinList cutPins(const AnchorHit &hit, WalkReach reach = WalkReach::CutSide);
	PinList ownPins(const AnchorHit &hit, const CutWalk &walk);
	bool isOwnPin(uint32_t ref_index, const Netlist::Pin *pin);
	bool hasCutPinCell(uint32_t ref_index, const PinList &pins);
	const ModWalker &walkerOf(RTLIL::Module *module);
	// walk along a cut wire, false when the ref is lost
	bool addCutPins(const Netlist::Instance *scope, RTLIL::SigBit bit, WalkTarget target, CutWalk &walk);
	bool passPorts(const Netlist::Instance *scope, RTLIL::SigBit root, WalkTarget target, CutWalk &walk);
	bool addUserPins(const Netlist::Instance *scope, const PortBit &at, WalkTarget target, CutWalk &walk);
	bool isReader(const Netlist::Instance *inst, const PortBit &at) const;
	bool passBarrier(const Netlist::Instance *scope, const PortBit &at, WalkTarget target, CutWalk &walk);
	bool addLeafPin(const Netlist::Pin *pin, const PortBit &at, WalkTarget target, CutWalk &walk);
	bool passDriverBuffer(const Netlist::Pin *pin, const PortBit &at, CutWalk &walk);
	bool passCell(const Netlist::Instance *scope, const PortBit &at, WalkTarget target, CutWalk &walk);
	bool addPinsAbove(const Netlist::Instance *scope, RTLIL::SigBit root, WalkTarget target, CutWalk &walk);
	bool addPinsBelow(const Netlist::Instance *inst, const PortBit &at, WalkTarget target, CutWalk &walk);
	InstanceList cellsBetween(uint32_t ref_index, bool has_id);
	bool isWiredOutput(const AnchorHit &hit, const PinList &cut_side);
	bool isFedOnlyBy(InstanceList todo, const InstanceList &cells, const InstanceList &between);
	bool queueDriversBetween(const Netlist::Pin *input, const InstanceList &cells, const InstanceList &between, pool<const Netlist::Instance *> &seen, InstanceList &todo);
	const InstanceList &driverCells(const Netlist::Net *net);
	InstanceList cellsUpTo(const HitList &hits, const pool<RTLIL::SigBit> &ends, bool has_id);
	CellSet cellsToward(const HitList &hits, const pool<RTLIL::SigBit> &ends, WalkTarget target);
	PinList loadsBehind(const AnchorHit &hit);
	NetList resolveNet(uint32_t ref_index);
	void addNetsAt(const NetPlace &place, const PinList &drivers, NetList &nets) const;
	const Netlist::Net *netNamedAt(const NetPlace &place) const;
	const Netlist::Net *netInScope(const Netlist::Net *net, const NetPlace &old, const Netlist::Net *named_net) const;
private:
	const NetView &view_;
	const TrackData &data_;
	ListMap<std::pair<uint32_t, Anchor::Role>, AnchorHit> hits_by_ref_role_;
	ListMap<std::pair<uint32_t, const Netlist::Instance *>, AnchorHit> cut_pin_hits_by_inst_; // CutPin hits, see isOwnPin
	pool<uint32_t> wire_pin_refs_; // a kept load pin whose cell became a wire or a new buffer, see ownPins
	dict<PortPlace, const Netlist::Pin *> port_pin_by_place_; // top pin at the anchored port wire
	ListMap<const NetPlace *, const Netlist::Net *> named_nets_by_place_;
	ListMap<const NetPlace *, const Netlist::Net *> named_nets_in_new_scopes_; // see addStagedHits
	HitList staged_hits_;                                                       // see addStagedHits
	std::map<uint32_t, dict<RTLIL::SigBit, const Netlist::Net *>> nets_by_scope_bit_; // by scope id, see netAt
	std::map<RTLIL::Module *, SigMap> alias_sigmaps_; // see netAt
	std::map<RTLIL::Module *, ModWalker> mod_walkers_;
	// by instance id, none when not entered
	std::vector<std::optional<std::string>> scope_paths_;
	dict<const Netlist::Net *, InstanceList> driver_cells_by_net_; // see driverCells
	dict<RTLIL::Module *, dict<std::vector<std::string>, const RTLIL::Cell *>> scopeinfos_; // by hdlname, see scopeinfoAt
	pool<int> new_scopes_; // at or below a scope with no id
};

std::optional<int> idOf(const RTLIL::Const &value);
std::optional<int> refIdOf(RTLIL::Design *design, const RTLIL::AttrObject *object);
std::optional<int> depthOf(RTLIL::Design *design, const RTLIL::AttrObject *object);
ObjectDepths idObjectDepths(RTLIL::Design *design);
std::vector<std::string> hdlnameOf(const RTLIL::Cell *cell);
std::vector<std::string> hdlnameOf(const RTLIL::Wire *wire);
std::vector<std::string> hdlnameOf(const RTLIL::AttrObject *object, const std::string &name, bool is_public);
void setRefId(RTLIL::Design *design, RTLIL::AttrObject *object, int id);
void addUsedObjects(const TrackedRef &ref, ObjectSet &used);
void addUsedLevels(const Netlist::Instance *inst, ObjectSet &used);
int keySeed(RTLIL::Design *design);
Anchor pinAnchor(const Netlist::Pin *pin, uint32_t ref_index, Anchor::Role role = Anchor::Role::Pin);
bool isAtOrBelow(const Netlist::Instance *inst, const Netlist::Instance *scope);
void ensureHdlname(RTLIL::Cell *cell);
void ensureHdlname(RTLIL::Wire *wire);
void ensureHdlname(RTLIL::AttrObject *object, const std::string &name);
bool isLeafDriver(const Netlist::Pin *pin);
bool isTieCell(const Netlist::Instance *inst);
InstanceList newDrivers(const TrackedRef &ref);
bool isBetween(const Netlist::Instance *inst, const InstanceList &between);
bool isAllBetween(const InstanceList &cells, const InstanceList &between);

inline const RTLIL::Const owned_keep("netview"); // a keep value only the tracker writes
void setOwnedAttribute(RTLIL::AttrObject *object, RTLIL::IdString attr);
void removeOwnedKeeps(RTLIL::Design *design);
RTLIL::SigBit cutBit(const RTLIL::Cell *barrier);
dict<RTLIL::Module *, std::vector<RTLIL::Cell *>> barriersByModule(RTLIL::Design *design);
void passConstants(RTLIL::Module *module, std::vector<RTLIL::Cell *> barriers);
void setPortBitsByRoot(RTLIL::Module *module, const SigMap &sigmap, const dict<RTLIL::SigBit, RTLIL::SigBit> &bit_by_root);
void removeCutWires(RTLIL::Module *module, RTLIL::IdString cut, const SigMap &view);
bool joinCutBits(RTLIL::Module *module, RTLIL::IdString cut, const SigMap &view, bool only_view_roots,
		 dict<RTLIL::SigBit, RTLIL::SigBit> &kept_by_cut);
bool isCutBit(RTLIL::SigBit bit, RTLIL::IdString cut);
RTLIL::SigBit keptBit(RTLIL::SigBit bit, const dict<RTLIL::SigBit, RTLIL::SigBit> &kept_by_cut);
void moveConnections(RTLIL::Module *module, const dict<RTLIL::SigBit, RTLIL::SigBit> &signal_by_moved_bit);
void moveCutInits(RTLIL::Module *module, const dict<RTLIL::SigBit, RTLIL::SigBit> &signal_by_moved_bit);
void moveInitsBack(RTLIL::Module *module, const std::vector<RTLIL::Cell *> &barriers);
std::vector<RTLIL::Cell *> trackedCells(RTLIL::Design *design);
const Netlist::Pin *findPortPin(const Netlist::Instance *inst, const Anchor &anchor);

template <typename T> std::vector<const T *> uniqueSorted(std::vector<const T *> objects)
{
	std::ranges::sort(objects, {}, &T::id);
	objects.erase(std::unique(objects.begin(), objects.end()), objects.end());
	return objects;
}

} // namespace detail

YOSYS_NAMESPACE_END

#endif
