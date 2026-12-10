#pragma once

#include "kernel/sigtools.h"

#include <cctype>

YOSYS_NAMESPACE_BEGIN

inline bool has_xilinx_async_reg(const RTLIL::AttrObject &object, const RTLIL::Module *module)
{
	for (const auto &[name, value] : object.attributes) {
		std::string key = module->design->twines().unescaped_str(name);
		std::transform(key.begin(), key.end(), key.begin(), [](unsigned char c) { return std::tolower(c); });
		if (key != "async_reg")
			continue;
		if (value.flags & RTLIL::CONST_FLAG_STRING) {
			std::string text = value.decode_string();
			std::transform(text.begin(), text.end(), text.begin(), [](unsigned char c) { return std::tolower(c); });
			if (text == "true")
				return true;
		} else if (value.as_bool()) {
			return true;
		}
	}
	return false;
}

inline pool<SigBit> xilinx_async_reg_bits(Module *module, const SigMap &sigmap)
{
	pool<SigBit> bits;
	for (auto wire : module->wires())
		if (has_xilinx_async_reg(*wire, module))
			for (auto bit : sigmap(wire))
				if (bit.wire)
					bits.insert(bit);
	return bits;
}

YOSYS_NAMESPACE_END
