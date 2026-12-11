#ifndef YOSYS_ATTRIBUTES_H
#define YOSYS_ATTRIBUTES_H

#include "kernel/rtlil.h"

#include <concepts>
#include <optional>

YOSYS_NAMESPACE_BEGIN

struct AttrTarget
{
	RTLIL::Module *owner;
	RTLIL::AttrObject *object;

	AttrTarget(RTLIL::Module *module) : owner(module), object(module) {}
	template<typename T> requires std::derived_from<T, RTLIL::AttrObject> && requires(T *object) { { object->module } -> std::convertible_to<RTLIL::Module *>; }
	AttrTarget(T *object) : owner(object->module), object(object) {}
	AttrTarget(RTLIL::Module *owner, RTLIL::AttrObject *object) : owner(owner), object(object) {}
};

struct AttrSource
{
	const RTLIL::Module *owner;
	const RTLIL::AttrObject *object;

	AttrSource(const RTLIL::Module *module) : owner(module), object(module) {}
	template<typename T> requires std::derived_from<T, RTLIL::AttrObject> && requires(const T *object) { { object->module } -> std::convertible_to<const RTLIL::Module *>; }
	AttrSource(const T *object) : owner(object->module), object(object) {}
	AttrSource(const RTLIL::Module *owner, const RTLIL::AttrObject *object) : owner(owner), object(object) {}
};

void transfer_specialized(AttrTarget target, AttrSource source);
void transfer_attributes(AttrTarget target, AttrSource source);
void absorb_specialized(AttrTarget target, AttrSource source);
void absorb_attributes(AttrTarget target, AttrSource source);
void slice_specialized(AttrTarget part, AttrSource whole, const std::vector<int> &bits);
void slice_attributes(AttrTarget part, AttrSource whole, const std::vector<int> &bits);

void import_attribute(AttrTarget target, RTLIL::IdString id, const RTLIL::Const &value);
void import_attributes(AttrTarget target, dict<RTLIL::IdString, RTLIL::Const> attributes);
void remove_attribute(AttrTarget target, RTLIL::IdString id);
std::optional<RTLIL::Const> export_attribute(AttrSource source, RTLIL::IdString id);

class ExportedAttributes
{
public:
	struct Entry {
		RTLIL::IdString name;
		const RTLIL::Const &value;
	};

	ExportedAttributes(AttrSource source);
	ExportedAttributes(const ExportedAttributes &) = delete;
	ExportedAttributes &operator=(const ExportedAttributes &) = delete;

	std::vector<Entry>::const_iterator begin() const { return entries.begin(); }
	std::vector<Entry>::const_iterator end() const { return entries.end(); }
	int size() const { return GetSize(entries); }
	dict<RTLIL::IdString, RTLIL::Const> to_dict() const;

private:
	std::vector<std::pair<RTLIL::IdString, RTLIL::Const>> specialized_values;
	std::vector<Entry> entries;
};

YOSYS_NAMESPACE_END

#endif
