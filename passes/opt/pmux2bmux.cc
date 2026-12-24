#include "kernel/yosys.h"
#include "kernel/attributes/transfer.h"
#include "kernel/sigtools.h"
#include "kernel/utils.h"

USING_YOSYS_NAMESPACE
PRIVATE_NAMESPACE_BEGIN

struct Pmux2BmuxPass : public Pass {
	Pmux2BmuxPass() : Pass("pmux2bmux", "transform $shl-decoded $pmux cells to $bmux cells") {}

	void help() override
	{
		//   |---v---|---v---|---v---|---v---|---v---|---v---|---v---|---v---|---v---|---v---|
		log("\n");
		log("    pmux2bmux [selection]\n");
		log("\n");
		log("Transform $pmux cells driven by a $shl one-hot decoder into $bmux cells.\n");
		log("This matches part selects from the Verific frontend, including controls\n");
		log("grouped by opt_reduce into $reduce_or cells.\n");
		log("\n");
	}

	void execute(std::vector<std::string> args, RTLIL::Design *design) override
	{
		log_header(design, "Executing PMUX2BMUX pass.\n");
		extra_args(args, 1, design);

		// Finds items with kind of shape:
		//             --------
		// i -----B--> | $shl |        ---------
		// 1'b1 --A--> |      | -Y-S-> | $pmux |
		//             --------        |       | -> Y
		//     (other ports)  ...  --> |       |
		//                             ---------
		// And folds into a single $bmux with i as the select input.
		// Also traverses $reduce_or cells on the $shl -Y-S-> $pmux path
		// that are often introduced by opt_reduce
		for (auto module : design->selected_modules()) {
			SigMap sigmap(module);
			dict<SigBit, pair<Cell *, int>> decoders;
			dict<SigBit, Cell *> reduce_ors;

			for (auto cell : module->cells()) {
				if (cell->type == ID($reduce_or)) {
					SigSpec y = sigmap(cell->getPort(ID::Y));
					if (!y.empty() && y[0].wire)
						reduce_ors[y[0]] = cell;
					continue;
				}

				if (cell->type == ID($shl)) {
					SigSpec a = sigmap(cell->getPort(ID::A));
					if (a.empty() || !a.is_fully_const() || a.as_const() != Const(1, GetSize(a)))
						continue;
					// exclude 1'b1 as it would sign extend with more 1's
					if (cell->getParam(ID::A_SIGNED).as_bool() && GetSize(a) == 1)
						continue;

					SigSpec y = sigmap(cell->getPort(ID::Y));
					int y_width = GetSize(y);
					if (y_width == 0 || (y_width & (y_width - 1)) != 0 || ceil_log2(y_width) != GetSize(cell->getPort(ID::B)))
						continue;

					for (int i = 0; i < y_width; i++)
						if (y[i].wire)
							decoders[y[i]] = {cell, i};
				}
			}

			pool<Cell *> cells_to_remove;
			for (auto pmux : module->selected_cells()) {
				if (pmux->type != ID($pmux) || pmux->attributes.get_bool(ID::keep))
					continue;

				SigSpec s = sigmap(pmux->getPort(ID::S));
				Cell *shl = nullptr;
				dict<int, int> decoded_arms;
				bool valid = true;
				for (int arm = 0; arm < GetSize(s) && valid; arm++) {
					auto group = reduce_ors.find(s[arm]);
					SigSpec bits = group == reduce_ors.end() ? SigSpec(s[arm]) : sigmap(group->second->getPort(ID::A));
					for (auto bit : bits) {
						if (bit == State::S0)
							continue;
						auto entry = decoders.find(bit);
						if (entry == decoders.end()) {
							valid = false;
							break;
						}
						const auto &[decoder, index] = entry->second;
						if ((shl && shl != decoder) || !decoded_arms.emplace(index, arm).second) {
							valid = false;
							break;
						}
						shl = decoder;
					}
				}
				if (!valid || !shl)
					continue;

				int width = GetSize(pmux->getPort(ID::Y));
				int64_t choices = GetSize(shl->getPort(ID::Y));
				if (choices * width >= RTLIL::WIDTH_LIMIT)
					continue;
				SigSpec new_data = pmux->getPort(ID::A).repeat(choices);
				SigSpec old_data = pmux->getPort(ID::B);
				for (const auto &[index, arm] : decoded_arms)
					new_data.replace(index * width, old_data.extract(arm * width, width));
				log_debug("replacing $pmux cell %s driven by $shl cell %s with $bmux\n", pmux->name, shl->name);
				SigSpec y = pmux->getPort(ID::Y);
				Cell *new_cell = module->addBmux(NEW_ID, new_data, shl->getPort(ID::B), y);
				copy_attributes(new_cell, pmux);
				pmux->unsetPort(ID::Y);
				cells_to_remove.insert(pmux);
			}
			for (auto cell : cells_to_remove) {
				module->remove(cell);
			}
		}
	}
} Pmux2BmuxPass;

PRIVATE_NAMESPACE_END
