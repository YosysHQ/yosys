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
#include <algorithm>
#include "kernel/yosys.h"
#include "kernel/celltypes.h"
#include "kernel/sigtools.h"
#include "kernel/log_help.h"

USING_YOSYS_NAMESPACE
PRIVATE_NAMESPACE_BEGIN

struct LtpWorker
{
	RTLIL::Design *design;
	RTLIL::Module *module;
	SigMap sigmap;

	dict<SigBit, tuple<int, SigBit, Cell*>> bits;
	dict<SigBit, dict<SigBit, Cell*>> bit2bits;
	dict<SigBit, tuple<SigBit, Cell*>> bit2ff;

	int maxlvl;
	SigBit maxbit;
	pool<SigBit> busy;

	LtpWorker(RTLIL::Module *module, bool noff) : design(module->design), module(module), sigmap(module)
	{
		CellTypes ff_celltypes;

		if (noff) {
			ff_celltypes.setup_internals_mem();
			ff_celltypes.setup_stdcells_mem();
		}

		for (auto wire : module->selected_wires())
			for (auto bit : sigmap(wire))
				bits[bit] = tuple<int, SigBit, Cell*>(-1, State::Sx, nullptr);

		for (auto cell : module->selected_cells())
		{
			pool<SigBit> src_bits, dst_bits;

			for (auto &conn : cell->connections())
				for (auto bit : sigmap(conn.second)) {
					if (cell->input(conn.first))
						src_bits.insert(bit);
					if (cell->output(conn.first))
						dst_bits.insert(bit);
				}

			if (noff && ff_celltypes.cell_known(cell->type)) {
				for (auto s : src_bits)
					for (auto d : dst_bits) {
						bit2ff[s] = tuple<SigBit, Cell*>(d, cell);
						break;
					}
				continue;
			}

			for (auto s : src_bits)
				if (bits.count(s))
					for (auto d : dst_bits)
						if (bits.count(d))
							bit2bits[s][d] = cell;
		}

		maxlvl = -1;
		maxbit = State::Sx;
	}

	void runner(SigBit bit, int level, SigBit from, Cell *via)
	{
		auto &bitinfo = bits.at(bit);

		if (get<0>(bitinfo) >= level)
			return;

		if (busy.count(bit) > 0) {
			log_warning("Detected loop at %s in %s\n", log_signal(bit), module);
			return;
		}

		busy.insert(bit);
		get<0>(bitinfo) = level;
		get<1>(bitinfo) = from;
		get<2>(bitinfo) = via;

		if (level > maxlvl) {
			maxlvl = level;
			maxbit = bit;
		}

		if (bit2bits.count(bit)) {
			for (auto &it : bit2bits.at(bit))
				runner(it.first, level+1, bit, it.second);
		}

		busy.erase(bit);
	}

	void printpath(SigBit bit)
	{
		auto &bitinfo = bits.at(bit);
		if (get<2>(bitinfo)) {
			printpath(get<1>(bitinfo));
			log("%5d: %s (via %s)\n", get<0>(bitinfo), log_signal(bit), get<2>(bitinfo));
		} else {
			log("%5d: %s\n", get<0>(bitinfo), log_signal(bit));
		}
	}

	void selectpath(SigBit bit, RTLIL::Selection &sel)
{
    if (get<0>(bits.at(bit)) < 0)
        return;

    while (true) {
        if (!bit.wire)
            break;

        sel.select(module, bit.wire);

        auto &bitinfo = bits.at(bit);
        Cell *via = get<2>(bitinfo);

        if (!via)
            break;

        sel.select(module, via);
        bit = get<1>(bitinfo);
    }
}
	void run(bool selectMode, RTLIL::Selection &sel, int topN)
{
    for (auto &it : bits)
        if (get<0>(it.second) < 0)
            runner(it.first, 0, State::Sx, nullptr);

    // Collect all sink bits.
    std::vector<SigBit> sinks;

    for (auto &it : bits)
        if (!bit2bits.count(it.first))
            sinks.push_back(it.first);

    // Sort by arrival level, deepest first.
    std::stable_sort(sinks.begin(), sinks.end(),
        [this](SigBit a, SigBit b) {
            return get<0>(bits.at(a)) > get<0>(bits.at(b));
        });

    if (sinks.size() > size_t(topN))
        sinks.resize(topN);

    if (sinks.empty()) {
        log("\n");
        log("Longest topological path in %s (length=-1).\n", module);
        return;
    }

    if (selectMode) {
        log("\n");

        if (topN == 1)
            log("Longest topological path in %s is length %d.\n",
                module, maxlvl);
        else
            log("Top %d topological paths in %s:\n",
                int(sinks.size()), module);

        for (size_t i = 0; i < sinks.size(); i++) {
            SigBit bit = sinks[i];

            if (topN > 1)
                log("Path %d (length=%d).\n",
                    int(i + 1), get<0>(bits.at(bit)));

            selectpath(bit, sel);
        }
    } else {
        for (size_t i = 0; i < sinks.size(); i++) {
            SigBit bit = sinks[i];

            log("\n");

            if (topN == 1)
                log("Longest topological path in %s (length=%d):\n",
                    module, get<0>(bits.at(bit)));
            else
                log("Topological path %d in %s (length=%d):\n",
                    int(i + 1), module, get<0>(bits.at(bit)));

            printpath(bit);

            if (bit2ff.count(bit))
                log("%5s: %s (via %s)\n", "ff",
                    log_signal(get<0>(bit2ff.at(bit))),
                    get<1>(bit2ff.at(bit)));
        }
    }

};

struct LtpPass : public Pass {
	LtpPass() : Pass("ltp", "print longest topological path") { }
	bool formatted_help() override {
		auto *help = PrettyHelp::get_current();
		help->set_group("passes/status");
		return false;
	}
	void help() override
	{
		//   |---v---|---v---|---v---|---v---|---v---|---v---|---v---|---v---|---v---|---v---|
		log("\n");
		log("    ltp [options] [selection]\n");
		log("\n");
		log("This command prints the longest topological path in the design. (Only considers\n");
		log("paths within a single module, so the design must be flattened.)\n");
		log("\n");
		log("    -noff\n");
		log("        automatically exclude FF cell types\n");
		log("\n");
		log("    -select\n");
		log("        select the path elements instead of printing\n");
		log("\n");
		log("    -top N\n");
        log("        print the N longest topological paths\n");
        log("\n");
	}
	void execute(std::vector<std::string> args, RTLIL::Design *design) override
	{
		bool noff = false;
		bool selectMode = false;
		int topN = 1;

		log_header(design, "Executing LTP pass (find longest path).\n");

		 size_t argidx;
		 for (argidx = 1; argidx < args.size(); argidx++) {
			 if (args[argidx] == "-noff") {
				 noff = true;
				 continue;
			 }
			 if (args[argidx] == "-select") {
				 selectMode = true;
				 continue;
			 }
			 if (args[argidx] == "-top" || args[argidx] == "-max") {
				 if (argidx + 1 >= args.size())
					 log_cmd_error("Missing argument for -top.\n");
				 topN = atoi(args[++argidx].c_str());
				 if (topN < 1)
					 log_cmd_error("Argument for -top must be positive.\n");
				 continue;
			 }
			 break;
		 }

		int origSelectPos = design->selection_stack.size() - 1;
		extra_args(args, argidx, design);

		auto newSelection = RTLIL::Selection::EmptySelection(design);

		for (Module *module : design->selected_modules())
		{
			if (module->has_processes_warn())
				continue;

			LtpWorker worker(module, noff);
			worker.run(selectMode, newSelection, topN);
		}

		if (selectMode) {
			log_assert(origSelectPos >= 0);
			design->selection_stack[origSelectPos] = newSelection;
			design->selection_stack[origSelectPos].optimize(design);
		}
	}
} LtpPass;

PRIVATE_NAMESPACE_END
