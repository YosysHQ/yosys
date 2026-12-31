#include <gtest/gtest.h>

#include "kernel/rtlil.h"
#include "kernel/yosys.h"

YOSYS_NAMESPACE_BEGIN

namespace {

std::vector<std::string> split_wire_names(const std::string &command, bool a_before_b_in_memory)
{
	RTLIL::Design design;
	auto module = design.addModule("\\top");
	auto a = module->addWire("\\a", 2);
	auto b = module->addWire("\\b", 2);
	if (std::less<RTLIL::Wire *>{}(a, b) != a_before_b_in_memory)
		module->swap_names(a, b);

	for (auto wire : module->wires())
		module->addNotGate(NEW_ID, State::S0, SigBit(wire, 0));

	Pass::call(&design, command);

	std::vector<std::string> names;
	for (auto wire : module->wires())
		names.push_back(wire->name.str());
	return names;
}

TEST(SplitnetsTest, WireOrderIndependentOfAddresses)
{
	for (auto command : {"splitnets", "splitnets -driver"}) {
		SCOPED_TRACE(command);
		auto names = split_wire_names(command, true);
		EXPECT_EQ(GetSize(names), 4);
		EXPECT_EQ(names, split_wire_names(command, false));
	}
}

}

YOSYS_NAMESPACE_END
