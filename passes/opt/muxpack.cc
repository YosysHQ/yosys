/*
 *  yosys -- Yosys Open SYnthesis Suite
 *
 *  Copyright (C) 2012  Claire Xenia Wolf <claire@yosyshq.com>
 *                2019  Eddie Hung    <eddie@fpgeh.com>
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

USING_YOSYS_NAMESPACE
PRIVATE_NAMESPACE_BEGIN

struct ExclusiveDatabase
{
	Module *module;
	const SigMap &sigmap;

	dict<SigBit, std::pair<SigSpec,std::vector<Const>>> sig_cmp_prev;

	ExclusiveDatabase(Module *module, const SigMap &sigmap) : module(module), sigmap(sigmap)
	{
		SigSpec const_sig, nonconst_sig;
		SigBit y_port;
		pool<Cell*> reduce_or;
		for (auto cell : module->cells()) {
			if (cell->type == ID($eq)) {
				SigSpec y_sig = sigmap(cell->getPort(ID::Y));
				if (GetSize(y_sig) == 0)
					continue;
				nonconst_sig = sigmap(cell->getPort(ID::A));
				const_sig = sigmap(cell->getPort(ID::B));
				if (!const_sig.is_fully_const()) {
					if (!nonconst_sig.is_fully_const())
						continue;
					std::swap(nonconst_sig, const_sig);
				}
				y_port = y_sig[0];
			}
			else if (cell->type == ID($logic_not)) {
				SigSpec y_sig = sigmap(cell->getPort(ID::Y));
				if (GetSize(y_sig) == 0)
					continue;
				nonconst_sig = sigmap(cell->getPort(ID::A));
				const_sig = Const(State::S0, GetSize(nonconst_sig));
				y_port = y_sig[0];
			}
			else if (cell->type == ID($reduce_or)) {
				reduce_or.insert(cell);
				continue;
			}
			else continue;

			log_assert(!nonconst_sig.empty());
			log_assert(!const_sig.empty());
			sig_cmp_prev[y_port] = std::make_pair(nonconst_sig,std::vector<Const>{const_sig.as_const()});
		}

		for (auto cell : reduce_or) {
			nonconst_sig = SigSpec();
			std::vector<Const> values;
			SigSpec a_port = sigmap(cell->getPort(ID::A));
			for (auto bit : a_port) {
				auto it = sig_cmp_prev.find(bit);
				if (it == sig_cmp_prev.end()) {
					nonconst_sig = SigSpec();
					break;
				}
				if (nonconst_sig.empty())
					nonconst_sig = it->second.first;
				else if (nonconst_sig != it->second.first) {
					nonconst_sig = SigSpec();
					break;
				}
				for (auto value : it->second.second)
					values.push_back(value);
			}
			if (nonconst_sig.empty())
				continue;
			SigSpec y_sig = sigmap(cell->getPort(ID::Y));
			if (GetSize(y_sig) == 0)
				continue;
			y_port = y_sig[0];
			sig_cmp_prev[y_port] = std::make_pair(nonconst_sig,std::move(values));
		}
	}

	struct SelectSet
	{
		SigSpec nonconst_sig;
		pool<Const> const_values;
		bool exclusive = true;
	};

	bool add(SelectSet &set, const SigSpec &sig) const
	{
		if (!set.exclusive)
			return false;

		for (auto bit : sig) {
			auto it = sig_cmp_prev.find(bit);
			if (it == sig_cmp_prev.end())
				return set.exclusive = false;

			if (set.nonconst_sig.empty())
				set.nonconst_sig = it->second.first;
			else if (set.nonconst_sig != it->second.first)
				return set.exclusive = false;

			for (auto &value : it->second.second)
				if (!set.const_values.insert(value).second)
					return set.exclusive = false;
		}

		return true;
	}
};


struct MuxpackWorker
{
	Module *module;
	SigMap sigmap;

	int mux_count, pmux_count;

	pool<Cell*> remove_cells;

	dict<SigSpec, Cell*> sig_chain_next;
	dict<SigSpec, Cell*> sig_chain_prev;
	pool<SigBit> sigbit_with_non_chain_users;
	pool<Cell*> chain_start_cells;
	std::vector<Cell*> mux_cells;

	ExclusiveDatabase excl_db;

	void make_sig_chain_next_prev()
	{
		for (auto wire : module->wires())
		{
			if (wire->port_output || wire->attributes.get_bool(ID::keep)) {
				for (auto bit : sigmap(wire))
					sigbit_with_non_chain_users.insert(bit);
			}
		}

		for (auto cell : module->cells())
		{
			if (cell->type.in(ID($mux), ID($pmux)) && !cell->attributes.get_bool(ID::keep))
			{
				SigSpec a_sig = sigmap(cell->getPort(ID::A));
				SigSpec y_sig = sigmap(cell->getPort(ID::Y));

				if (sig_chain_next.count(a_sig))
					for (auto a_bit : a_sig)
						sigbit_with_non_chain_users.insert(a_bit);
				else
					sig_chain_next[a_sig] = cell;

				sig_chain_prev[y_sig] = cell;
				mux_cells.push_back(cell);
				continue;
			}

			for (auto conn : cell->connections())
				if (cell->input(conn.first))
					for (auto bit : sigmap(conn.second))
						sigbit_with_non_chain_users.insert(bit);
		}

		// A port can serve as a chain link only if its full sigspec matches
		// some chain producer's Y. Bits used by any other input port
		// have non-chain users.
		for (auto cell : mux_cells)
		{
			SigSpec a_sig = sigmap(cell->getPort(ID::A));

			if (!sig_chain_prev.count(a_sig))
				for (auto bit : a_sig)
					sigbit_with_non_chain_users.insert(bit);
			for (auto bit : sigmap(cell->getPort(ID::B)))
				sigbit_with_non_chain_users.insert(bit);
			for (auto bit : sigmap(cell->getPort(ID::S)))
				sigbit_with_non_chain_users.insert(bit);
		}
	}

	bool is_start_cell(Cell* cell)
	{
		SigSpec a_sig = sigmap(cell->getPort(ID::A));

		if (!sig_chain_prev.count(a_sig))
			return true;

		for (auto bit : a_sig)
			if (sigbit_with_non_chain_users.count(bit))
				return true;

		return false;
	}

	void find_chain_start_cells()
	{
		for (auto cell : mux_cells)
			if (is_start_cell(cell))
				chain_start_cells.insert(cell);
	}

	vector<vector<Cell*>> create_chains(Cell *start_cell)
	{
		vector<vector<Cell*>> chains;
		ExclusiveDatabase::SelectSet selects;

		Cell *c = start_cell;
		while (true)
		{
			SigSpec s_sig = sigmap(c->getPort(ID::S));

			if (chains.empty() || !excl_db.add(selects, s_sig)) {
				chains.emplace_back();
				selects = ExclusiveDatabase::SelectSet();
				excl_db.add(selects, s_sig);
			}
			chains.back().push_back(c);

			auto next = sig_chain_next.find(sigmap(c->getPort(ID::Y)));
			if (next == sig_chain_next.end())
				break;

			c = next->second;
			if (chain_start_cells.count(c) != 0)
				break;
		}

		return chains;
	}

	void process_chain(vector<Cell*> &chain)
	{
		if (GetSize(chain) < 2)
			return;

		int cases = GetSize(chain);
		Cell *first_cell = chain.front();
		Cell *last_cell = chain.back();

		log("Converting %s.%s ... %s.%s to a pmux with %d cases.\n",
			module, first_cell, module, last_cell, cases);

		mux_count += cases;
		pmux_count += 1;

		first_cell->type = ID($pmux);

		SigSpec b_sig = first_cell->getPort(ID::B);
		SigSpec s_sig = first_cell->getPort(ID::S);

		for (int i = 1; i < cases; i++) {
			Cell* prev_cell = chain[i-1];
			Cell* cursor_cell = chain[i];
			log_assert(sigmap(prev_cell->getPort(ID::Y)) == sigmap(cursor_cell->getPort(ID::A)));
			b_sig.append(cursor_cell->getPort(ID::B));
			s_sig.append(cursor_cell->getPort(ID::S));
			remove_cells.insert(cursor_cell);
		}

		first_cell->setPort(ID::B, b_sig);
		first_cell->setPort(ID::S, s_sig);
		first_cell->setParam(ID::S_WIDTH, GetSize(s_sig));
		first_cell->setPort(ID::Y, last_cell->getPort(ID::Y));
	}

	void cleanup()
	{
		for (auto cell : remove_cells)
			module->remove(cell);

		remove_cells.clear();
		sig_chain_next.clear();
		sig_chain_prev.clear();
		chain_start_cells.clear();
		mux_cells.clear();
	}

	MuxpackWorker(Module *module) :
			module(module), sigmap(module), mux_count(0), pmux_count(0), excl_db(module, sigmap)
	{
		make_sig_chain_next_prev();
		find_chain_start_cells();

		for (auto c : chain_start_cells) {
			for (auto &chain : create_chains(c))
				process_chain(chain);
		}

		cleanup();
	}
};

struct MuxpackPass : public Pass {
	MuxpackPass() : Pass("muxpack", "$mux/$pmux cascades to $pmux") { }
	void help() override
	{
		//   |---v---|---v---|---v---|---v---|---v---|---v---|---v---|---v---|---v---|---v---|
		log("\n");
		log("    muxpack [selection]\n");
		log("\n");
		log("This pass converts cascaded chains of $pmux cells (e.g. those create from case\n");
		log("constructs) and $mux cells (e.g. those created by if-else constructs) into\n");
		log("$pmux cells.\n");
		log("\n");
		log("This optimisation is conservative --- it will only pack $mux or $pmux cells\n");
		log("whose select lines are driven by '$eq' cells with other such cells if it can be\n");
		log("certain that their select inputs are mutually exclusive.\n");
		log("\n");
	}
	void execute(std::vector<std::string> args, RTLIL::Design *design) override
	{
		log_header(design, "Executing MUXPACK pass ($mux cell cascades to $pmux).\n");

		size_t argidx;
		for (argidx = 1; argidx < args.size(); argidx++)
		{
			break;
		}
		extra_args(args, argidx, design);

		int mux_count = 0;
		int pmux_count = 0;

		for (auto module : design->selected_modules()) {
			MuxpackWorker worker(module);
			mux_count += worker.mux_count;
			pmux_count += worker.pmux_count;
		}

		log("Converted %d (p)mux cells into %d pmux cells.\n", mux_count, pmux_count);
	}
} MuxpackPass;

PRIVATE_NAMESPACE_END
