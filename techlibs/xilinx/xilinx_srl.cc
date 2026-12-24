/*
 *  yosys -- Yosys Open SYnthesis Suite
 *
 *  Copyright (C) 2012  Claire Xenia Wolf <claire@yosyshq.com>
 *            (C) 2019  Eddie Hung    <eddie@fpgeh.com>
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
#include "techlibs/xilinx/xilinx_srl.h"

USING_YOSYS_NAMESPACE
PRIVATE_NAMESPACE_BEGIN

void add_fixed_shreg(XilinxSrlFixed &pm, const vector<Cell*> &chain)
{
	log("Found fixed chain of length %d (%s):\n", GetSize(chain), chain.front()->type.unescape());

	SigSpec initval;
	for (auto cell : chain) {
		log_debug("    %s\n", cell);
		if (cell->type.in(ID($_DFF_N_), ID($_DFF_P_), ID($_DFFE_NN_), ID($_DFFE_NP_), ID($_DFFE_PN_), ID($_DFFE_PP_))) {
			SigBit Q = cell->getPort(ID::Q);
			log_assert(Q.wire);
			if (Q.wire->attributes.has(ID::init)) {
				Const &init = Q.wire->attributes.at(ID::init);
				initval.append(init[Q.offset]);
				init.set(Q.offset, State::Sx);
			}
			else
				initval.append(State::Sx);
		}
		else if (cell->type.in(ID(FDRE), ID(FDRE_1))) {
			if (cell->getParam(ID::INIT).as_bool())
				initval.append(State::S1);
			else
				initval.append(State::S0);
		}
		else
			log_abort();
		pm.autoremove(cell);
	}

	auto first_cell = chain.back();
	auto last_cell = chain.front();
	Cell *c = pm.module->addCell(NEW_ID, ID($__XILINX_SHREG_));
	pm.module->swap_names(c, first_cell);

	if (first_cell->type.in(ID($_DFF_N_), ID($_DFF_P_), ID($_DFFE_NN_), ID($_DFFE_NP_), ID($_DFFE_PN_), ID($_DFFE_PP_), ID(FDRE), ID(FDRE_1))) {
		c->setParam(ID::DEPTH, GetSize(chain));
		c->setParam(ID::INIT, initval.as_const());
		if (first_cell->type.in(ID($_DFF_P_), ID($_DFFE_PN_), ID($_DFFE_PP_)))
			c->setParam(ID(CLKPOL), 1);
		else if (first_cell->type.in(ID($_DFF_N_), ID($_DFFE_NN_), ID($_DFFE_NP_), ID(FDRE_1)))
			c->setParam(ID(CLKPOL), 0);
		else if (first_cell->type.in(ID(FDRE))) {
			if (!first_cell->getParam(ID(IS_C_INVERTED)).as_bool())
				c->setParam(ID(CLKPOL), 1);
			else
				c->setParam(ID(CLKPOL), 0);
		}
		else
			log_abort();
		if (first_cell->type.in(ID($_DFFE_NP_), ID($_DFFE_PP_), ID(FDRE), ID(FDRE_1)))
			c->setParam(ID(ENPOL), 1);
		else if (first_cell->type.in(ID($_DFFE_NN_), ID($_DFFE_PN_)))
			c->setParam(ID(ENPOL), 0);
		else
			c->setParam(ID(ENPOL), 2);

		c->setPort(ID::C, first_cell->getPort(ID::C));
		c->setPort(ID::D, first_cell->getPort(ID::D));
		c->setPort(ID::Q, last_cell->getPort(ID::Q));
		c->setPort(ID::L, GetSize(chain)-1);
		if (first_cell->type.in(ID($_DFF_N_), ID($_DFF_P_)))
			c->setPort(ID::E, State::S1);
		else if (first_cell->type.in(ID($_DFFE_NN_), ID($_DFFE_NP_), ID($_DFFE_PN_), ID($_DFFE_PP_)))
			c->setPort(ID::E, first_cell->getPort(ID::E));
		else if (first_cell->type.in(ID(FDRE), ID(FDRE_1)))
			c->setPort(ID::E, first_cell->getPort(ID(CE)));
		else
			log_abort();
	}
	else
		log_abort();

	log("    -> %s (%s)\n", c, c->type.unescape());
}

void run_fixed(XilinxSrlFixed &pm, const XilinxSrlFixed::Match &st)
{
	if (pm.port(st.first, ID::R, State::S0).is_fully_zero()) {
		add_fixed_shreg(pm, pm.longest_chain);
		return;
	}
	if (GetSize(pm.longest_chain) <= std::max(pm.minlen, 1))
		return;
	for (auto cell : pm.longest_chain)
		if (pm.param(cell, ID::INIT, State::S0).as_bool())
			return;
	// an FDRE_1 is an FDRE with an inverted clock
	bool clk_inverted = st.first->type == ID::FDRE_1 || pm.param(st.first, ID::IS_C_INVERTED, State::S0).as_bool();
	SigSpec group_key = {pm.port(st.first, ID::C), pm.port(st.first, ID::CE), pm.port(st.first, ID::R)};
	group_key.append(clk_inverted);
	pm.reset_groups[group_key].push_back(pm.longest_chain);
}

void add_reset_group(XilinxSrlFixed &pm, const vector<vector<Cell*>> &chains)
{
	int ff_count = 0, max_len = 0;
	pool<int> lens;
	for (auto &chain : chains) {
		ff_count += GetSize(chain);
		max_len = std::max(max_len, GetSize(chain));
		lens.insert(GetSize(chain));
	}
	// a slice has 2 ffs per lut
	int saved_ff_count = ff_count - GetSize(chains) - (max_len - 1);
	int added_lut_count = GetSize(chains) + GetSize(lens);
	if (saved_ff_count < 2 * added_lut_count)
		return;

	Cell *proto_cell = chains.front().front();
	SigBit reset = pm.port(proto_cell, ID::R);
	log("Found %d fixed chains with reset %s:\n", GetSize(chains), log_signal(reset));

	// valid[k] is 1 after k shifts since reset
	SigSpec valid = State::S1;
	valid.append(pm.module->addWire(NEW_ID, max_len - 1));
	for (int k = 1; k < max_len; k++) {
		Cell *valid_ff = pm.module->addCell(NEW_ID, proto_cell);
		valid_ff->attributes.clear();
		valid_ff->setParam(ID::INIT, State::S0);
		valid_ff->setPort(ID::D, valid[k-1]);
		valid_ff->setPort(ID::Q, valid[k]);
	}

	dict<int, SigBit> last_reset_by_len;
	for (int len : lens) {
		last_reset_by_len[len] = pm.module->addWire(NEW_ID);
		SigSpec lut_in = {valid[len-1], reset};
		// R | ~valid
		pm.module->addLut(NEW_ID, lut_in, last_reset_by_len[len], Const(0b1011, 4));
	}
	for (auto &chain : chains) {
		chain.front()->setPort(ID::R, last_reset_by_len.at(GetSize(chain)));
		add_fixed_shreg(pm, {chain.begin() + 1, chain.end()});
	}
}

void detach_bmux_lane(Cell *bmux, int lane)
{
	SigSpec A = bmux->getPort(ID::A);
	SigSpec Y = bmux->getPort(ID::Y);
	for (int i = lane; i < GetSize(A); i += GetSize(Y))
		A[i] = State::Sx;
	Y[lane] = bmux->module->addWire(NEW_ID);
	bmux->setPort(ID::A, A);
	bmux->setPort(ID::Y, Y);
}

void run_variable(XilinxSrlVariable &pm, const XilinxSrlVariable::Match &st)
{
	log("Found variable chain of length %d (%s):\n", GetSize(pm.chain), st.first->type.unescape());

	SigSpec initval;
	for (const auto &i : pm.chain) {
		auto cell = i.first;
		auto slice = i.second;
		log_debug("    %s\n", cell);
		if (cell->type.in(ID($_DFF_N_), ID($_DFF_P_), ID($_DFFE_NN_), ID($_DFFE_NP_), ID($_DFFE_PN_), ID($_DFFE_PP_), ID($dff), ID($dffe))) {
			SigBit Q = cell->getPort(ID::Q)[slice];
			log_assert(Q.wire);
			// keep init, the flops can stay alive
			if (Q.wire->attributes.has(ID::init))
				initval.append(Q.wire->attributes.at(ID::init)[Q.offset]);
			else
				initval.append(State::Sx);
		}
		else
			log_abort();
	}

	auto first_cell = pm.chain.back().first;
	auto first_slice = pm.chain.back().second;

	Cell *c = pm.module->addCell(NEW_ID, ID($__XILINX_SHREG_));
	pm.module->swap_names(c, first_cell);

	if (first_cell->type.in(ID($_DFF_N_), ID($_DFF_P_), ID($_DFFE_NN_), ID($_DFFE_NP_), ID($_DFFE_PN_), ID($_DFFE_PP_), ID($dff), ID($dffe))) {
		c->setParam(ID::DEPTH, GetSize(pm.chain));
		c->setParam(ID::INIT, initval.as_const());
		Const clkpol, enpol;
		if (first_cell->type.in(ID($_DFF_P_), ID($_DFFE_PN_), ID($_DFFE_PP_)))
			clkpol = 1;
		else if (first_cell->type.in(ID($_DFF_N_), ID($_DFFE_NN_), ID($_DFFE_NP_)))
			clkpol = 0;
		else if (first_cell->type.in(ID($dff), ID($dffe)))
			clkpol = first_cell->getParam(ID::CLK_POLARITY);
		else
			log_abort();
		if (first_cell->type.in(ID($_DFFE_NP_), ID($_DFFE_PP_)))
			enpol = 1;
		else if (first_cell->type.in(ID($_DFFE_NN_), ID($_DFFE_PN_)))
			enpol = 0;
		else if (first_cell->type.in(ID($dffe)))
			enpol = first_cell->getParam(ID::EN_POLARITY);
		else
			enpol = 2;
		c->setParam(ID(CLKPOL), clkpol);
		c->setParam(ID(ENPOL), enpol);

		if (first_cell->type.in(ID($_DFF_N_), ID($_DFF_P_), ID($_DFFE_NN_), ID($_DFFE_NP_), ID($_DFFE_PN_), ID($_DFFE_PP_)))
			c->setPort(ID::C, first_cell->getPort(ID::C));
		else if (first_cell->type.in(ID($dff), ID($dffe)))
			c->setPort(ID::C, first_cell->getPort(ID::CLK));
		else
			log_abort();
		c->setPort(ID::D, first_cell->getPort(ID::D)[first_slice]);
		c->setPort(ID::Q, st.shiftx->getPort(ID::Y)[st.lane]);
		c->setPort(ID::L, st.shiftx->getPort(st.shiftx->type == ID($bmux) ? ID::S : ID::B));
		if (first_cell->type.in(ID($_DFF_N_), ID($_DFF_P_), ID($dff)))
			c->setPort(ID::E, State::S1);
		else if (first_cell->type.in(ID($_DFFE_NN_), ID($_DFFE_NP_), ID($_DFFE_PN_), ID($_DFFE_PP_)))
			c->setPort(ID::E, first_cell->getPort(ID::E));
		else if (first_cell->type.in(ID($dffe)))
			c->setPort(ID::E, first_cell->getPort(ID::EN));
		else
			log_abort();
	}
	else
		log_abort();

	if (st.stride == 1)
		pm.autoremove(st.shiftx);
	else
		detach_bmux_lane(st.shiftx, st.lane);

	log("    -> %s (%s)\n", c, c->type.unescape());
}

struct XilinxSrlPass : public Pass {
	XilinxSrlPass() : Pass("xilinx_srl", "Xilinx shift register extraction") { }
	void help() override
	{
		//   |---v---|---v---|---v---|---v---|---v---|---v---|---v---|---v---|---v---|---v---|
		log("\n");
		log("    xilinx_srl [options] [selection]\n");
		log("\n");
		log("This pass converts chains of built-in flops (bit-level: $_DFF_[NP]_, $_DFFE_*\n");
		log("and word-level: $dff, $dffe) as well as Xilinx flops (FDRE, FDRE_1) into a\n");
		log("$__XILINX_SHREG cell. Chains must be of the same cell type, clock, clock\n");
		log("polarity, enable, and enable polarity (where relevant).\n");
		log("Flops with resets are only inferred for FDRE/FDRE_1 chains with a sync reset.\n");
		log("\n");
		log("    -minlen N\n");
		log("        min length of shift register (default = 3)\n");
		log("\n");
		log("    -fixed\n");
		log("        infer fixed-length shift registers.\n");
		log("\n");
		log("    -variable\n");
		log("        infer variable-length shift registers (i.e. fixed-length shifts where\n");
		log("        each element also fans-out to a $shiftx or $bmux cell).\n");
		log("\n");
	}

	void execute(std::vector<std::string> args, RTLIL::Design *design) override
	{
		log_header(design, "Executing XILINX_SRL pass (Xilinx shift register extraction).\n");

		bool fixed = false;
		bool variable = false;
		int minlen = 3;

		size_t argidx;
		for (argidx = 1; argidx < args.size(); argidx++)
		{
			if (args[argidx] == "-minlen" && argidx+1 < args.size()) {
				minlen = atoi(args[++argidx].c_str());
				continue;
			}
			if (args[argidx] == "-fixed") {
				fixed = true;
				continue;
			}
			if (args[argidx] == "-variable") {
				variable = true;
				continue;
			}
			break;
		}
		extra_args(args, argidx, design);

		if (!fixed && !variable)
			log_cmd_error("'-fixed' and/or '-variable' must be specified.\n");

		for (auto module : design->selected_modules()) {
			MatchContext ctx(module);
			vector<Cell*> cells = module->selected_cells();
			XilinxSrlFixed srl_fixed(ctx, cells);
			XilinxSrlVariable srl_variable(ctx, cells);
			srl_fixed.minlen = minlen;
			srl_variable.minlen = minlen;

			if (fixed) {
				srl_fixed.run(run_fixed);
				for (auto &[key, chains] : srl_fixed.reset_groups)
					add_reset_group(srl_fixed, chains);
			}
			if (variable)
				srl_variable.run(run_variable);
		}
	}
} XilinxSrlPass;

PRIVATE_NAMESPACE_END
