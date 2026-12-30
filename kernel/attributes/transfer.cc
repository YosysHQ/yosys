#include "kernel/attributes/transfer.h"

YOSYS_NAMESPACE_BEGIN

static bool same_pools(AttrTarget target, SpecializedSource source)
{
	return source.owner->design == target.owner->design;
}

static SrcRef src_in_target_pool(AttrTarget target, SpecializedSource source)
{
	if (same_pools(target, source))
		return source.attributes->get_src();
	return src_pool(target.owner).copy_from(src_pool(source.owner), source.attributes->get_src());
}

void copy_specialized_attributes(AttrTarget target, SpecializedSource source)
{
	target.object->attributes.set_src(src_in_target_pool(target, source));
}

void copy_attributes(AttrTarget target, AttrSource source)
{
	RTLIL::copy_attr_dict(plain_attribute_dict(target.object->attributes), plain_attribute_dict(source.object->attributes), source.owner->design, target.owner->design);
	copy_specialized_attributes(target, source);
}

void absorb_specialized_attributes(AttrTarget target, SpecializedSource source)
{
	SrcRef merged = src_pool(target.owner).merge(target.object->attributes.get_src(), src_in_target_pool(target, source));
	if (merged != SrcRef::Null)
		target.object->attributes.set_src(merged);
}

void absorb_attributes(AttrTarget target, AttrSource source)
{
	absorb_specialized_attributes(target, source);
}

void fill_specialized_attributes(AttrTarget target, SpecializedSource source)
{
	if (!target.object->attributes.has_src())
		target.object->attributes.set_src(src_in_target_pool(target, source));
}

void fill_attributes(AttrTarget target, AttrSource source)
{
	auto &plain = plain_attribute_dict(target.object->attributes);
	for (auto &[id, value] : plain_attribute_dict(source.object->attributes)) {
		RTLIL::IdString target_id = same_pools(target, source) ? id : target.owner->twines().copy_from(source.owner->twines(), id);
		plain.emplace(target_id, value);
	}
	fill_specialized_attributes(target, source);
}

void slice_specialized_attributes(AttrTarget part, SpecializedSource whole, const std::vector<int> &)
{
	part.object->attributes.set_src(src_in_target_pool(part, whole));
}

void slice_attributes(AttrTarget part, AttrSource whole, const std::vector<int> &bits)
{
	slice_specialized_attributes(part, whole, bits);
}

YOSYS_NAMESPACE_END
