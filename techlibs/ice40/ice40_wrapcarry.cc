/*
 *  yosys -- Yosys Open SYnthesis Suite
 *
 *  Copyright (C) 2012  Claire Xenia Wolf <claire@yosyshq.com>
 *
 *  Permission to use, copy, modify, and/or distribute this software for any
 *  purpose with or without fee is hereby granted, provided that the above
 *  copyright notice and this permission notice appear in all copies.
 *
 *  THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES
 *  WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF
 *  MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR
 *  ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES
 *  WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN
 *  ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF
 *  OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
 *
 */

#include "kernel/yosys.h"
#include "kernel/attributes/import_export.h"
#include "techlibs/ice40/ice40_wrapcarry.h"

USING_YOSYS_NAMESPACE
PRIVATE_NAMESPACE_BEGIN

void create_ice40_wrapcarry(Ice40Wrapcarry &pm, const Ice40Wrapcarry::Match &st)
{
#if 0
	log("\n");
	log("carry: %s\n", st.carry ? st.carry->name.unescape() : "--");
	log("lut:   %s\n", st.lut ? st.lut->name.unescape() : "--");
#endif

	log("  replacing SB_LUT + SB_CARRY with $__ICE40_CARRY_WRAPPER cell.\n");

	Cell *cell = pm.module->addCell(NEW_ID, ID($__ICE40_CARRY_WRAPPER));
	pm.module->swap_names(cell, st.carry);

	cell->setPort(ID::A, st.carry->getPort(ID(I0)));
	cell->setPort(ID::B, st.carry->getPort(ID(I1)));
	auto CI = st.carry->getPort(ID::CI);
	cell->setPort(ID::CI, CI);
	cell->setPort(ID::CO, st.carry->getPort(ID::CO));

	cell->setPort(ID(I0), st.lut->getPort(ID(I0)));
	auto I3 = st.lut->getPort(ID(I3));
	if (pm.sigmap(CI) == pm.sigmap(I3)) {
		cell->setParam(ID(I3_IS_CI), State::S1);
		I3 = State::Sx;
	}
	else
		cell->setParam(ID(I3_IS_CI), State::S0);
	cell->setPort(ID(I3), I3);
	cell->setPort(ID::O, st.lut->getPort(ID::O));
	cell->setParam(ID::LUT, st.lut->getParam(ID(LUT_INIT)));

	TwinePool &twines = cell->twines();
	for (auto &entry : export_attributes(st.carry))
		import_attribute(cell, twines.add(stringf("\\SB_CARRY.%s", twines.str(entry.name))), entry.value);
	for (auto &entry : export_attributes(st.lut))
		import_attribute(cell, twines.add(stringf("\\SB_LUT4.%s", twines.str(entry.name))), entry.value);
	cell->attributes.set_src(st.carry->attributes.has_src() ? st.carry->attributes.get_src() : st.lut->attributes.get_src());
	import_attribute(cell, twines.add("\\SB_LUT4.name"), Const(st.lut->name.str()));
	if (st.carry->attributes.get_bool(ID::keep) || st.lut->attributes.get_bool(ID::keep))
		cell->attributes[ID::keep] = true;

	pm.autoremove(st.carry);
	pm.autoremove(st.lut);
}

struct Ice40WrapCarryPass : public Pass {
	Ice40WrapCarryPass() : Pass("ice40_wrapcarry", "iCE40: wrap carries") { }
	void help() override
	{
		//   |---v---|---v---|---v---|---v---|---v---|---v---|---v---|---v---|---v---|---v---|
		log("\n");
		log("    ice40_wrapcarry [selection]\n");
		log("\n");
		log("Wrap manually instantiated SB_CARRY cells, along with their associated SB_LUT4s,\n");
		log("into an internal $__ICE40_CARRY_WRAPPER cell for preservation across technology\n");
		log("mapping.\n");
		log("\n");
		log("Attributes on both cells will have their names prefixed with 'SB_CARRY.' or\n");
		log("'SB_LUT4.' and attached to the wrapping cell.\n");
		log("A (* keep *) attribute on either cell will be logically OR-ed together.\n");
		log("\n");
		log("    -unwrap\n");
		log("        unwrap $__ICE40_CARRY_WRAPPER cells back into SB_CARRYs and SB_LUT4s,\n");
		log("        including restoring their attributes.\n");
		log("\n");
	}
	void execute(std::vector<std::string> args, RTLIL::Design *design) override
	{
		bool unwrap = false;

		log_header(design, "Executing ICE40_WRAPCARRY pass (wrap carries).\n");

		size_t argidx;
		for (argidx = 1; argidx < args.size(); argidx++)
		{
			if (args[argidx] == "-unwrap") {
				unwrap = true;
				continue;
			}
			break;
		}
		extra_args(args, argidx, design);

		for (auto module : design->selected_modules()) {
			if (!unwrap) {
				MatchContext ctx(module);
				Ice40Wrapcarry(ctx, module->selected_cells()).run(create_ice40_wrapcarry);
			} else {
				for (auto cell : module->selected_cells()) {
					if (cell->type != ID($__ICE40_CARRY_WRAPPER))
						continue;

					auto carry = module->addCell(NEW_ID, ID(SB_CARRY));
					carry->setPort(ID(I0), cell->getPort(ID::A));
					carry->setPort(ID(I1), cell->getPort(ID::B));
					carry->setPort(ID::CI, cell->getPort(ID::CI));
					carry->setPort(ID::CO, cell->getPort(ID::CO));
					module->swap_names(carry, cell);
					TwinePool &twines = module->twines();
					IdString lut_name_attr = twines.add("\\SB_LUT4.name");
					auto lut_name = cell->attributes.find(lut_name_attr);
					auto lut = lut_name != cell->attributes.end()
						? module->addCell(lut_name->second.decode_string(), ID($lut))
						: module->addCell(NEW_ID, ID($lut));
					lut->setParam(ID::WIDTH, 4);
					lut->setParam(ID::LUT, cell->getParam(ID::LUT));
					auto I3 = cell->getPort(cell->getParam(ID(I3_IS_CI)).as_bool() ? ID::CI : ID(I3));
					lut->setPort(ID::A, { I3, cell->getPort(ID::B), cell->getPort(ID::A), cell->getPort(ID(I0)) });
					lut->setPort(ID::Y, cell->getPort(ID::O));

					Const src;
					for (const auto &a : cell->attributes) {
						std::string aname = twines.str(a.first);
						if (aname.starts_with("\\SB_CARRY.\\"))
							carry->attributes[twines.add(aname.substr(strlen("\\SB_CARRY.")))] = a.second;
						else if (aname.starts_with("\\SB_LUT4.\\"))
							lut->attributes[twines.add(aname.substr(strlen("\\SB_LUT4.")))] = a.second;
						else if (a.first == ID::src)
							src = a.second;
						else if (a.first.in(lut_name_attr, ID::keep, ID::module_not_derived))
							continue;
						else
							log_abort();
					}

					if (!src.empty()) {
						carry->attributes.insert(std::make_pair(ID::src, src));
						lut->attributes.insert(std::make_pair(ID::src, src));
					}

					module->remove(cell);
				}
			}
		}
	}
} Ice40WrapCarryPass;

PRIVATE_NAMESPACE_END
