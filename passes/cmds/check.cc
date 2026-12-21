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
#include "kernel/sigtools.h"
#include "kernel/celledges.h"
#include "kernel/newcelltypes.h"
#include "kernel/utils.h"
#include "kernel/log_help.h"
#include "kernel/mem.h"

USING_YOSYS_NAMESPACE
PRIVATE_NAMESPACE_BEGIN

struct CheckPass : public Pass {
	CheckPass() : Pass("check", "check for obvious problems in the design") { }
	bool formatted_help() override {
		auto *help = PrettyHelp::get_current();
		help->set_group("passes/status");
		return false;
	}
	void help() override
	{
		//   |---v---|---v---|---v---|---v---|---v---|---v---|---v---|---v---|---v---|---v---|
		log("\n");
		log("    check [options] [selection]\n");
		log("\n");
		log("This pass identifies the following problems in the current design:\n");
		log("\n");
		log("  - combinatorial loops\n");
		log("  - two or more conflicting drivers for one wire\n");
		log("  - used wires that do not have a driver\n");
		log("  - cells of an internal ($-prefixed) type that is neither a known cell type\n");
		log("    nor a module in the design\n");
		log("\n");
		log("Options:\n");
		log("\n");
		log("    -noinit\n");
		log("        also check for wires which have the 'init' attribute set\n");
		log("\n");
		log("    -initdrv\n");
		log("        also check for wires that have the 'init' attribute set and are not\n");
		log("        driven by an FF cell type\n");
		log("\n");
		log("    -noundef\n");
		log("        also check for used signals with undefined (x or z) constant bits\n");
		log("\n");
		log("    -mapped\n");
		log("        also check for internal cells that have not been mapped to cells of the\n");
		log("        target architecture\n");
		log("\n");
		log("    -nolatches\n");
		log("        also check for latch cells ($dlatch, $adlatch, $dlatchsr and their\n");
		log("        $_DLATCH_*/$_DLATCHSR_* mappings) remaining in the design. Use this\n");
		log("        before techmapping in flows that must not emit latches. Cells marked\n");
		log("        with the 'always_latch' attribute are not reported.\n");
		log("\n");
		log("    -latchonly\n");
		log("        check only for latch cells (as listed under -nolatches), skipping all\n");
		log("        other checks.\n");
		log("\n");
		log("    -allow-tbuf\n");
		log("        modify the -mapped behavior to still allow $_TBUF_ cells\n");
		log("\n");
		log("    -assert\n");
		log("        produce a runtime error if any problems are found in the current design\n");
		log("\n");
		log("    -force-detailed-loop-check\n");
		log("        for the detection of combinatorial loops, use a detailed connectivity\n");
		log("        model for all internal cells for which it is available. This disables\n");
		log("        falling back to a simpler overapproximating model for those cells for\n");
		log("        which the detailed model is expected costly.\n");
		log("\n");
	}
	void execute(std::vector<std::string> args, RTLIL::Design *design) override
	{
		int counter = 0;
		bool noinit = false;
		bool initdrv = false;
		bool noundef = false;
		bool mapped = false;
		bool nolatches = false;
		bool latchonly = false;
		bool allow_tbuf = false;
		bool assert_mode = false;
		bool force_detailed_loop_check = false;
		bool suggest_detail = false;

		size_t argidx;
		for (argidx = 1; argidx < args.size(); argidx++) {
			if (args[argidx] == "-noinit") {
				noinit = true;
				continue;
			}
			if (args[argidx] == "-initdrv") {
				initdrv = true;
				continue;
			}
			if (args[argidx] == "-noundef") {
				noundef = true;
				continue;
			}
			if (args[argidx] == "-mapped") {
				mapped = true;
				continue;
			}
			if (args[argidx] == "-nolatches") {
				nolatches = true;
				continue;
			}
			if (args[argidx] == "-latchonly") {
				latchonly = true;
				continue;
			}
			if (args[argidx] == "-allow-tbuf") {
				allow_tbuf = true;
				continue;
			}
			if (args[argidx] == "-assert") {
				assert_mode = true;
				continue;
			}
			if (args[argidx] == "-force-detailed-loop-check") {
				force_detailed_loop_check = true;
				continue;
			}
			break;
		}
		extra_args(args, argidx, design);

		log_header(design, "Executing CHECK pass (checking for obvious problems).\n");

		for (auto module : design->selected_whole_modules_warn())
		{
			log("Checking module %s...\n", module);

			// latch-only mode only flags latches, skipping the (potentially false-positive mid-flow) undriven/driver/loop checks below
			if (latchonly) {
				for (auto cell : module->cells())
					if (!cell->get_bool_attribute(ID::always_latch) && (
						cell->type.in(ID($dlatch), ID($adlatch), ID($dlatchsr)) ||
						cell->type.begins_with("$_DLATCH_") || cell->type.begins_with("$_DLATCHSR_"))) {
						log_warning("Cell %s.%s is a latch of type %s.\n", module, cell, cell->type.unescape());
						counter++;
					}
				continue;
			}

			SigMap sigmap(module);
			dict<SigBit, vector<string>> wire_drivers;
			dict<SigBit, Cell *> driver_cells;
			dict<SigBit, int> wire_drivers_count;
			pool<SigBit> used_wires;
			pool<SigBit> used_undef;
			TopoSort<std::pair<RTLIL::IdString, int>> topo;

			auto use_sig = [&](const SigSpec &sig) {
				for (auto raw : sig) {
					SigBit bit = sigmap(raw);
					if (bit.wire)
						used_wires.insert(bit);
					else if (noundef && (bit == State::Sx || bit == State::Sz))
						used_undef.insert(raw);
				}
			};

			for (auto &proc_it : module->processes)
			{
				pool<SigBit> proc_driven_bits;
				std::vector<RTLIL::CaseRule*> all_cases = {&proc_it.second->root_case};
				for (size_t i = 0; i < all_cases.size(); i++) {
					for (auto action : all_cases[i]->actions) {
						for (auto bit : sigmap(action.first)) {
							wire_drivers[bit].push_back(
								stringf("action %s <= %s (case rule) in process %s",
										log_signal(action.first), log_signal(action.second), module->twines().unescaped_str(proc_it.first)));
							if (bit.wire)
								proc_driven_bits.insert(bit);
						}

						use_sig(action.second);
					}
					for (auto switch_ : all_cases[i]->switches) {
						for (auto case_ : switch_->cases) {
							all_cases.push_back(case_);
							for (auto compare : case_->compare)
								use_sig(compare);
						}
					}
				}
				for (auto &sync : proc_it.second->syncs) {
					use_sig(sync->signal);
					for (auto action : sync->actions) {
						for (auto bit : sigmap(action.first)) {
							wire_drivers[bit].push_back(
								stringf("action %s <= %s (sync rule) in process %s",
										log_signal(action.first), log_signal(action.second), module->twines().unescaped_str(proc_it.first)));
							if (bit.wire && sync->type != RTLIL::SyncType::STi)
								proc_driven_bits.insert(bit);
						}
						use_sig(action.second);
					}
					for (auto memwr : sync->mem_write_actions) {
						use_sig(memwr.address);
						use_sig(memwr.data);
						use_sig(memwr.enable);
					}
				}
				for (auto bit : proc_driven_bits)
					wire_drivers_count[bit]++;
			}

			struct CircuitEdgesDatabase : AbstractCellEdgesDatabase {
				TopoSort<std::pair<RTLIL::IdString, int>> &topo;
				SigMap sigmap;
				bool force_detail;

				CircuitEdgesDatabase(TopoSort<std::pair<RTLIL::IdString, int>> &topo, SigMap &sigmap, bool force_detail)
					: topo(topo), sigmap(sigmap), force_detail(force_detail) {}

				void add_edge(RTLIL::Cell *cell, RTLIL::IdString from_port, int from_bit,
							  RTLIL::IdString to_port, int to_bit, int) override {
					SigSpec from_portsig = cell->getPort(from_port);
					SigSpec to_portsig = cell->getPort(to_port);
					log_assert(from_bit >= 0 && from_bit < from_portsig.size());
					log_assert(to_bit >= 0 && to_bit < to_portsig.size());
					SigBit from = sigmap(from_portsig[from_bit]);
					SigBit to = sigmap(to_portsig[to_bit]);

					if (from.wire && to.wire)
						topo.edge(std::make_pair(IdString(from.wire->name), from.offset), std::make_pair(IdString(to.wire->name), to.offset));
				}

				bool detail_costly(Cell *cell) {
					// Only check cell types where edge data can explode quadratically with port widths.
					if (!cell->type.in(
							ID($add), ID($sub),
							ID($shl), ID($shr), ID($sshl), ID($sshr), ID($shift), ID($shiftx),
							ID($mul), ID($div), ID($mod), ID($divfloor), ID($modfloor), ID($pow),
							ID($lut), ID($sop), ID($alu), ID($lcu), ID($macc), ID($macc_v2),
							ID($pmux), ID($bmux)))
						return false;

					int in_widths = 0, out_widths = 0;

					if (cell->type.in(ID($pmux), ID($bmux))) {
						// We're skipping inputs A and B, since each of their bits contributes only one edge
						in_widths = GetSize(cell->getPort(ID::S));
						out_widths = GetSize(cell->getPort(ID::Y));
					} else {
						for (auto &conn : cell->connections()) {
							if (cell->input(conn.first))
								in_widths += conn.second.size();
							if (cell->output(conn.first))
								out_widths += conn.second.size();
						}
					}

					const int threshold = 1024;

					// if the multiplication may overflow we will catch it here
					if (in_widths + out_widths >= threshold)
						return true;

					if (in_widths * out_widths >= threshold)
						return true;

					return false;
				}

				bool add_edges_from_cell(Cell *cell) {
					if (force_detail || !detail_costly(cell)) {
						if (AbstractCellEdgesDatabase::add_edges_from_cell(cell))
							return true;
					}

					// We don't have accurate cell edges, do the fallback of all input-output pairs
					for (auto &conn : cell->connections()) {
						if (cell->input(conn.first))
						for (auto bit : sigmap(conn.second))
						if (bit.wire)
							topo.edge(std::make_pair(IdString(bit.wire->name), bit.offset),
									  std::make_pair(IdString(cell->name), -1));

						if (cell->output(conn.first))
						for (auto bit : sigmap(conn.second))
						if (bit.wire)
							topo.edge(std::make_pair(IdString(cell->name), -1),
									  std::make_pair(IdString(bit.wire->name), bit.offset));
					}

					// Return false to signify the fallback
					return false;
				}
			};

			CircuitEdgesDatabase edges_db(topo, sigmap, force_detailed_loop_check);

			pool<Cell *> coarsened_cells;
			for (auto cell : module->cells())
			{
				if (cell->type.begins_with("$") && !yosys_celltypes.cell_known(cell->type) && design->module(cell->type) == nullptr) {
					log_warning("Cell %s.%s has unknown internal type %s.\n", module, cell, cell->type.unescape());
					counter++;
				}

				if (mapped && cell->type.begins_with("$") && design->module(cell->type) == nullptr) {
					if (allow_tbuf && cell->type == ID($_TBUF_)) goto cell_allowed;
					log_warning("Cell %s.%s is an unmapped internal cell of type %s.\n", module, cell, cell->type.unescape());
					counter++;
				cell_allowed:;
				}

				if (
					nolatches && !cell->get_bool_attribute(ID::always_latch) && (
					cell->type.in(ID($dlatch), ID($adlatch), ID($dlatchsr)) ||
					cell->type.begins_with("$_DLATCH_") || cell->type.begins_with("$_DLATCHSR_"))
				) {
					log_warning("Cell %s.%s is a latch of type %s.\n", module, cell, cell->type.unescape());
					counter++;
				}

				for (auto &conn : cell->connections()) {
					bool input = cell->input(conn.first);
					bool output = cell->output(conn.first);

					if (input) {
						use_sig(conn.second);
					}

					SigSpec sig = sigmap(conn.second);
					for (int i = 0; i < sig.size(); i++) {
						SigBit bit = sig[i];

						if (output && !input && bit.wire)
						wire_drivers_count[bit]++;
						if (output && (bit.wire || !input))
							wire_drivers[bit].push_back(stringf("port %s[%d] of cell %s (%s)", cell->twines().unescaped_str(conn.first), i,
																cell, cell->type.unescape()));
						if (output)
							driver_cells[bit] = cell;
					}
				}

				if (yosys_celltypes.cell_evaluable(cell->type) || cell->type.in(ID($mem_v2), ID($memrd), ID($memrd_v2), ID($barrier)) \
						|| cell->is_builtin_ff()) {
					if (!edges_db.add_edges_from_cell(cell))
						coarsened_cells.insert(cell);
				}
			}

			pool<SigBit> init_bits;

			for (auto wire : module->wires()) {
				if (wire->port_input) {
					SigSpec sig = sigmap(wire);
					for (int i = 0; i < GetSize(sig); i++)
						if (sig[i].wire || !wire->port_output)
							wire_drivers[sig[i]].push_back(stringf("module input %s[%d]", wire, i));
				}
				if (wire->port_output)
					use_sig(wire);
				if (wire->port_input && !wire->port_output)
					for (auto bit : sigmap(wire))
						if (bit.wire) wire_drivers_count[bit]++;
				if (wire->attributes.count(ID::init)) {
					Const initval = wire->attributes.at(ID::init);
					for (int i = 0; i < GetSize(initval) && i < GetSize(wire); i++)
						if (initval[i] == State::S0 || initval[i] == State::S1)
							init_bits.insert(sigmap(SigBit(wire, i)));
					if (noinit) {
						log_warning("Wire %s.%s has an unprocessed 'init' attribute.\n", module, wire);
						counter++;
					}
				}
			}

			for (auto state : {State::S0, State::S1, State::Sx})
				if (wire_drivers.count(state)) {
					string message = stringf("Drivers conflicting with a constant %s driver:\n", log_signal(state));
					for (auto str : wire_drivers[state])
						message += stringf("    %s\n", str);
					log_warning("%s", message);
					counter++;
				}

			for (auto it : wire_drivers)
				if (wire_drivers_count[it.first] > 1) {
					string message = stringf("multiple conflicting drivers for %s.%s:\n", module, log_signal(it.first));
					for (auto str : it.second)
						message += stringf("    %s\n", str);
					log_warning("%s", message);
					counter++;
				}

			for (auto bit : used_wires)
				if (!wire_drivers.count(bit)) {
					log_warning("Wire %s.%s is used but has no driver.\n", module, log_signal(bit));
					counter++;
				}

			topo.sort();
			for (auto &loop : topo.loops) {
				string message = stringf("found logic loop in module %s:\n", module);

				// `loop` only contains wire bits, or an occasional special helper node for cells for
				// which we have done the edges fallback. The cell and its ports that led to an edge are
				// a piece of information we need to recover now. For that we need to have the previous
				// wire bit of the loop at hand.
				SigBit prev;
				for (auto it = loop.rbegin(); it != loop.rend(); it++)
				if (it->second != -1) { // skip the fallback helper nodes
					prev = SigBit(module->wire(it->first), it->second);
					break;
				}
				log_assert(prev != SigBit());

				for (auto &pair : loop) {
					if (pair.second == -1)
						continue; // helper node for edges fallback, we can ignore it

					struct MatchingEdgePrinter : AbstractCellEdgesDatabase {
						std::string &message;
						SigMap &sigmap;
						SigBit from, to;
						int nhits;
						const int HITS_LIMIT = 3;

						MatchingEdgePrinter(std::string &message, SigMap &sigmap, SigBit from, SigBit to)
							: message(message), sigmap(sigmap), from(from), to(to), nhits(0) {}

						void add_edge(RTLIL::Cell *cell, RTLIL::IdString from_port, int from_bit,
									  RTLIL::IdString to_port, int to_bit, int) override {
							SigBit edge_from = sigmap(cell->getPort(from_port))[from_bit];
							SigBit edge_to = sigmap(cell->getPort(to_port))[to_bit];

							if (edge_from == from && edge_to == to && nhits++ < HITS_LIMIT)
								message += stringf("      %s[%d] --> %s[%d]\n", cell->twines().unescaped_str(from_port), from_bit,
												   cell->twines().unescaped_str(to_port), to_bit);
							if (nhits == HITS_LIMIT)
								message += "      ...\n";
						}
					};

					Wire *wire = module->wire(pair.first);
					log_assert(wire);
					SigBit bit(wire, pair.second);
					log_assert(driver_cells.count(bit));
					Cell *driver = driver_cells.at(bit);

					std::string driver_src;
					if (driver->has_attribute(ID::src)) {
						std::string src_attr = driver->get_src_attribute();
						driver_src = stringf(" source: %s", src_attr);
					}

					message += stringf("    cell %s (%s)%s\n", driver, driver->type.unescape(), driver_src);

					if (!coarsened_cells.count(driver)) {
						MatchingEdgePrinter printer(message, sigmap, prev, bit);
						printer.add_edges_from_cell(driver);
					} else {
						message += "      (cell's internal connectivity overapproximated; loop may be a false positive)\n";
						suggest_detail = true;
					}

					if (wire->name.isPublic()) {
						std::string wire_src;
						if (wire->has_attribute(ID::src)) {
							std::string src_attr = wire->get_src_attribute();
							wire_src = stringf(" source: %s", src_attr);
						}
						message += stringf("    wire %s%s\n", log_signal(SigBit(wire, pair.second)), wire_src);
					}

					prev = bit;
				}
				log_warning("%s", message);
				counter++;
			}

			if (initdrv)
			{
				for (auto cell : module->cells())
				{
					if (cell->is_builtin_ff() == 0)
						continue;

					for (auto bit : sigmap(cell->getPort(ID::Q)))
						init_bits.erase(bit);
				}

				SigSpec init_sig(init_bits);
				init_sig.sort_and_unify();

				for (auto chunk : init_sig.chunks()) {
					log_warning("Wire %s.%s has 'init' attribute and is not driven by an FF cell.\n", module, log_signal(chunk));
					counter++;
				}
			}

			if (noundef) {
				for (auto &raw : used_undef) {
					string message = raw.wire ?
						stringf("Wire %s in module %s is driven by an undefined value\n",
							log_signal(raw), module) :
						stringf("Undefined constant %s used in module %s\n", log_signal(raw), module);
					string src = "";
					if (RTLIL::Wire* wire = raw.wire) {
						src = wire->get_src_attribute();
						src += ": ";
					}
					log_warning("%s%s", src, message);
					counter++;
				}
			}
		}

		log("Found and reported %d problems.\n", counter);

		if (suggest_detail)
			log("Consider re-running with '-force-detailed-loop-check' to rule out false positives.\n");

		if (assert_mode && counter > 0)
			log_error("Found %d problems in 'check -assert'.\n", counter);
	}
} CheckPass;

struct CheckMemPass : public Pass {
	CheckMemPass() : Pass("check_mem", "check for obvious memory problems in the design") { }
	bool formatted_help() override {
		auto *help = PrettyHelp::get_current();
		help->set_group("passes/status");

		auto content_root = help->get_root();

		content_root->usage("check_mem [selection]");
		content_root->paragraph(
			"This pass identifies the following problems in the current design: "
			"addressing invalid memory."
		);

		content_root->option("-non-const", "also check non-const address signals (may produce false-positives)");
		content_root->option("-assert", "produce a runtime error if any problems are found in the current design");

		return true;
	}
	void execute(std::vector<std::string> args, RTLIL::Design *design) override
	{
		int counter = 0;
		bool assert_mode = false;
		bool nonconst_mode = false;
		size_t argidx;
		for (argidx = 1; argidx < args.size(); argidx++) {
			if (args[argidx] == "-assert") {
				assert_mode = true;
				continue;
			}
			if (args[argidx] == "-non-const") {
				nonconst_mode = true;
				continue;
			}
			break;
		}

		extra_args(args, argidx, design);

		log_header(design, "Executing CHECK_MEM pass.\n");

		for (auto *module : design->selected_unboxed_modules_warn()) {
			for (auto mem : Mem::get_selected_memories(module)) {
				int min_addr = mem.mem->start_offset;
				int max_addr = mem.mem->size + min_addr - 1;
				for (auto &init : mem.inits) {
					int start = init.addr.as_int();
					if (start < min_addr) {
						log_warning("Mem %s.%s starts at %d but initializes address %d.\n", module, mem.mem, min_addr, start);
						counter++;
					}
					int end = start + (GetSize(init.data) / mem.width) - 1;
					if (end > max_addr) {
						log_warning("Mem %s.%s ends at %d but initializes address %d.\n", module, mem.mem, max_addr, end);
						counter++;
					}
				}

				auto check_addr = [min_addr, max_addr, &counter, module, &mem, &nonconst_mode](SigSpec &addr_sig, const char* access) {
					if (addr_sig.is_fully_const()) {
						auto addr = addr_sig.as_int();
						if (addr < min_addr || addr > max_addr) {
							log_warning("Mem %s.%s contains entries for addresses %d..%d but %s address %d.\n", module, mem.mem, min_addr, max_addr, access, addr);
							counter++;
						}
					} else if (nonconst_mode) {
						// TODO check addr_sig.has_const() for constant MSb/LSb that may change effective min/max
						// TODO consider sat solver for variable addresses
						int addr_sig_min = 0;
						int addr_sig_max = (1 << addr_sig.size()) - 1;
						if (min_addr > addr_sig_min || max_addr < addr_sig_max) {
							log_warning("Mem %s.%s contains entries for addresses %d..%d but has a potentially dangerous non-const input %s\n", module, mem.mem, min_addr, max_addr, log_signal(addr_sig));
							counter++;
						}
					}
				};

				// TODO test ABITS and WIDTH?
				// TODO can we limit ports via selection?
				for (auto &rd_port : mem.rd_ports)
					check_addr(rd_port.addr, "reads");
				for (auto &wr_port : mem.wr_ports)
					check_addr(wr_port.addr, "writes");
			}
		}

		if (assert_mode && counter > 0)
			log_error("Found %d problems in 'check_mem -assert'.\n", counter);
	}
} CheckMemPass;

PRIVATE_NAMESPACE_END
