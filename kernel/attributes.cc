#include "kernel/attributes.h"

YOSYS_NAMESPACE_BEGIN

static bool same_pools(AttrTarget target, AttrSource source)
{
	return source.owner->design == target.owner->design;
}

static SrcRef src_in_target_pool(AttrTarget target, AttrSource source)
{
	if (same_pools(target, source))
		return source.object->src();
	return target.owner->srcs().copy_from(source.owner->srcs(), source.object->src());
}

void transfer_specialized(AttrTarget target, AttrSource source)
{
	target.object->set_src(src_in_target_pool(target, source));
}

void transfer_attributes(AttrTarget target, AttrSource source)
{
	RTLIL::copy_attr_dict(target.object->attributes, source.object->attributes, source.owner->design, target.owner->design);
	transfer_specialized(target, source);
}

void absorb_specialized(AttrTarget target, AttrSource source)
{
	SrcRef merged = target.owner->srcs().merge(target.object->src(), src_in_target_pool(target, source));
	if (merged != SrcRef::Null)
		target.object->set_src(merged);
}

void absorb_attributes(AttrTarget target, AttrSource source)
{
	for (auto &[id, value] : source.object->attributes) {
		RTLIL::IdString target_id = same_pools(target, source) ? id : target.owner->twines().copy_from(source.owner->twines(), id);
		target.object->attributes.emplace(target_id, value);
	}
	absorb_specialized(target, source);
}

void slice_specialized(AttrTarget part, AttrSource whole, const std::vector<int> &)
{
	part.object->set_src(src_in_target_pool(part, whole));
}

void slice_attributes(AttrTarget part, AttrSource whole, const std::vector<int> &bits)
{
	slice_specialized(part, whole, bits);
}

YOSYS_NAMESPACE_END
