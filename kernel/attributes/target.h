#ifndef YOSYS_ATTRIBUTES_TARGET_H
#define YOSYS_ATTRIBUTES_TARGET_H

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

struct SpecializedSource
{
	const RTLIL::Module *owner;
	const RTLIL::SpecializedAttributes *attributes;

	SpecializedSource(const RTLIL::Module *module) : owner(module), attributes(&module->attributes) {}
	template<typename T> requires std::derived_from<T, RTLIL::AttrObject> && requires(const T *object) { { object->module } -> std::convertible_to<const RTLIL::Module *>; }
	SpecializedSource(const T *object) : owner(object->module), attributes(&object->attributes) {}
	SpecializedSource(AttrSource source) : owner(source.owner), attributes(&source.object->attributes) {}
	SpecializedSource(const RTLIL::Module *owner, const RTLIL::SpecializedAttributes *attributes) : owner(owner), attributes(attributes) {}
};

YOSYS_NAMESPACE_END

#endif
