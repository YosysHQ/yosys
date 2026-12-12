#ifndef VERILOG_COMMON_H
#define VERILOG_COMMON_H

#include "kernel/yosys_common.h"

YOSYS_NAMESPACE_BEGIN

// Internal unstable header

// Declared range for array dimension.
struct dimension_t {
	int range_right;     // lsb in [msb:lsb]
	int range_width;     // msb - lsb + 1
	bool range_swapped;  // if the declared msb < lsb, msb and lsb above are swapped

	// Declared index of the element at the given position, counted from the lsb end.
	int index(int lsb_position) const
	{
		return range_right + (range_swapped ? range_width - 1 - lsb_position : lsb_position);
	}
};

YOSYS_NAMESPACE_END

#endif
