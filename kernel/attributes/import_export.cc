#include "kernel/attributes/import_export.h"
#include "kernel/utils.h"

YOSYS_NAMESPACE_BEGIN

static void import_src(AttrTarget target, const RTLIL::Const &value)
{
	if (!value.empty() && !(value.flags & RTLIL::CONST_FLAG_STRING))
		log_error("Attribute `src' must be a string.\n");
	target.object->attributes.set_src(src_pool(target.owner).add_parsed(value.decode_string()));
}

static void check_not_reserved(AttrTarget target, RTLIL::IdString id)
{
	if (id.isPublic())
		return;
	std::string name = target.owner->twines().str(id);
	if (name == "$signal_src" || name == "$compare_src")
		log_error("Attribute `%s' is reserved for source locations inside processes.\n", name);
}

static void import_unchecked(AttrTarget target, RTLIL::IdString id, const RTLIL::Const &value)
{
	if (id == ID::src)
		import_src(target, value);
	else
		plain_attribute_dict(target.object->attributes)[id] = value;
}

void import_attribute(AttrTarget target, RTLIL::IdString id, const RTLIL::Const &value)
{
	check_not_reserved(target, id);
	import_unchecked(target, id, value);
}

void import_attributes(AttrTarget target, dict<RTLIL::IdString, RTLIL::Const> attributes)
{
	for (auto &[id, value] : attributes)
		check_not_reserved(target, id);
	auto &plain = plain_attribute_dict(target.object->attributes);
	target.object->attributes.set_src(SrcRef::Null);
	if (!attributes.count(ID::src)) {
		plain = std::move(attributes);
		return;
	}
	plain.clear();
	plain.reserve(attributes.size());
	for (auto &[id, value] : reversed(attributes))
		import_unchecked(target, id, value);
}

void remove_attribute(AttrTarget target, RTLIL::IdString id)
{
	if (id == ID::src)
		target.object->attributes.set_src(SrcRef::Null);
	else
		plain_attribute_dict(target.object->attributes).erase(id);
}

std::string src_string(SpecializedSource source)
{
	return src_pool(source.owner).str(source.attributes->get_src());
}

const std::vector<RTLIL::IdString> &src_locations(SpecializedSource source)
{
	return src_pool(source.owner).locations(source.attributes->get_src());
}

std::optional<RTLIL::Const> export_attribute(AttrSource source, RTLIL::IdString id)
{
	if (id == ID::src) {
		if (!source.object->attributes.has_src())
			return std::nullopt;
		return RTLIL::Const(src_string(source));
	}
	const auto &plain = plain_attribute_dict(source.object->attributes);
	auto it = plain.find(id);
	if (it == plain.end())
		return std::nullopt;
	return it->second;
}

ExportedAttributes::ExportedAttributes(AttrSource source)
{
	for (RTLIL::IdString id : RTLIL::specialized_attributes)
		if (std::optional<RTLIL::Const> value = export_attribute(source, id))
			specialized_values.emplace_back(id, std::move(*value));
	const auto &plain = plain_attribute_dict(source.object->attributes);
	entries.reserve(specialized_values.size() + plain.size());
	for (auto &[id, value] : specialized_values)
		entries.push_back({id, value});
	for (auto &[id, value] : plain)
		entries.push_back({id, value});
}

dict<RTLIL::IdString, RTLIL::Const> ExportedAttributes::to_dict() const
{
	dict<RTLIL::IdString, RTLIL::Const> result;
	for (auto &[name, value] : reversed(entries))
		result.emplace(name, value);
	return result;
}

pool<std::string> decode_strpool(const RTLIL::Const &value)
{
	pool<std::string> data;
	for (auto &token : split_tokens(value.decode_string(), "|"))
		data.insert(token);
	return data;
}

std::vector<int> decode_intvec(const RTLIL::Const &value)
{
	std::vector<int> data;
	for (const auto &s : split_tokens(value.decode_string())) {
		char *end = nullptr;
		errno = 0;
		long number = strtol(s.c_str(), &end, 10);
		if (end != s.c_str() + s.size())
			log_cmd_error("Literal for intvec attribute has invalid format\n");
		if (errno == ERANGE || number < INT_MIN || number > INT_MAX)
			log_cmd_error("Literal for intvec attribute is out of range\n");
		data.push_back(number);
	}
	return data;
}

RTLIL::Const encode_intvec(const std::vector<int> &data)
{
	std::string text;
	for (int number : data) {
		if (!text.empty())
			text += " ";
		text += std::to_string(number);
	}
	return RTLIL::Const(text);
}

YOSYS_NAMESPACE_END
