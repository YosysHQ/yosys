#ifndef YOSYS_ATTRIBUTES_H
#define YOSYS_ATTRIBUTES_H

#include "kernel/rtlil.h"

#include <concepts>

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

YOSYS_NAMESPACE_END

#endif
