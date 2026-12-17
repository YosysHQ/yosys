#ifndef YOSYS_ATTRIBUTES_IMPORT_EXPORT_H
#define YOSYS_ATTRIBUTES_IMPORT_EXPORT_H

#include "kernel/attributes/target.h"

#include <optional>

YOSYS_NAMESPACE_BEGIN

void import_attribute(AttrTarget target, RTLIL::IdString id, const RTLIL::Const &value);
void import_attributes(AttrTarget target, dict<RTLIL::IdString, RTLIL::Const> attributes);
void remove_attribute(AttrTarget target, RTLIL::IdString id);

std::optional<RTLIL::Const> export_attribute(AttrSource source, RTLIL::IdString id);
std::string src_string(SpecializedSource source);
const std::vector<RTLIL::IdString> &src_locations(SpecializedSource source);

class ExportedAttributes
{
public:
	struct Entry {
		RTLIL::IdString name;
		const RTLIL::Const &value;
	};

	ExportedAttributes(const ExportedAttributes &) = delete;
	ExportedAttributes &operator=(const ExportedAttributes &) = delete;

	std::vector<Entry>::const_iterator begin() const { return entries.begin(); }
	std::vector<Entry>::const_iterator end() const { return entries.end(); }
	dict<RTLIL::IdString, RTLIL::Const> to_dict() const;

private:
	friend ExportedAttributes export_attributes(AttrSource source);

	ExportedAttributes(AttrSource source);

	std::vector<std::pair<RTLIL::IdString, RTLIL::Const>> specialized_values;
	std::vector<Entry> entries;
};

inline ExportedAttributes export_attributes(AttrSource source) { return ExportedAttributes(source); }

pool<std::string> decode_strpool(const RTLIL::Const &value);
std::vector<int> decode_intvec(const RTLIL::Const &value);
RTLIL::Const encode_intvec(const std::vector<int> &data);

YOSYS_NAMESPACE_END

#endif
