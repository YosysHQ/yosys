#ifndef YOSYS_ATTRIBUTES_TRANSFER_H
#define YOSYS_ATTRIBUTES_TRANSFER_H

#include "kernel/attributes/target.h"

YOSYS_NAMESPACE_BEGIN

void copy_specialized_attributes(AttrTarget target, SpecializedSource source);
void copy_attributes(AttrTarget target, AttrSource source);
void absorb_specialized_attributes(AttrTarget target, SpecializedSource source);
void absorb_attributes(AttrTarget target, AttrSource source);
void fill_specialized_attributes(AttrTarget target, SpecializedSource source);
void fill_attributes(AttrTarget target, AttrSource source);
void slice_specialized_attributes(AttrTarget part, SpecializedSource whole, const std::vector<int> &bits);
void slice_attributes(AttrTarget part, AttrSource whole, const std::vector<int> &bits);

YOSYS_NAMESPACE_END

#endif
