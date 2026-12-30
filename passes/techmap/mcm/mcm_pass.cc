/*
 *  yosys -- Yosys Open SYnthesis Suite
 *
 *  Copyright (C) 2012  Nick Allison <nick@yosyshq.com>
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

#include "mcm.h"
#include "hcub.h"

#include "kernel/yosys.h"
#include "kernel/sigtools.h"

#include "libs/bigint/BigUnsigned.hh"
#include "libs/bigint/BigIntegerLibrary.hh"

#include <algorithm>
#include <functional>
#include <limits>
#include <utility>

using namespace Yosys::Mcm;
using namespace Yosys::Mcm::Hcub;

namespace Yosys {

struct McmItem {
	Cell *cell;
	UnsignedContainer magnitude;
	bool is_signed;
	bool is_negative;
};

struct McmGroup {
	SigSpec input;
	bool is_signed = false;
	bool is_negative = false;
	std::vector<McmItem> items;
};

using McmGroupMap = std::map<std::pair<SigSpec, bool>, McmGroup>;

struct McmPlan {
	std::vector<int> active_items;
	std::vector<AOp> ops;
	std::set<UnsignedContainer> negated;
	std::map<UnsignedContainer, int> demand;
	std::map<UnsignedContainer, int> raw_width;
	std::map<UnsignedContainer, int> depths;
	long long shared_cost = 0;
	long long independent_cost = 0;
};

// grabbed from kernel/calc.cc, can we just export it instead
static BigInteger const2big(const RTLIL::Const &val, bool as_signed, int &undef_bit_pos)
{
	BigUnsigned mag;

	BigInteger::Sign sign = BigInteger::positive;
	State inv_sign_bit = RTLIL::State::S1;
	auto num_bits = val.size();

	if (as_signed && num_bits && val[num_bits-1] == RTLIL::State::S1) {
		inv_sign_bit = RTLIL::State::S0;
		sign = BigInteger::negative;
		num_bits--;
	}

	for (auto i = 0; i < num_bits; i++)
		if (val[i] == RTLIL::State::S0 || val[i] == RTLIL::State::S1)
			mag.setBit(i, val[i] == inv_sign_bit);
		else if (undef_bit_pos < 0)
			undef_bit_pos = i;

	if (sign == BigInteger::negative)
		mag += 1;

	return BigInteger(mag, sign);
}

struct McmWorker {
	Module *module;
	SigMap sigmap;
	McmConfig config;
	int n_groups = 0;
	int n_muls = 0;
	int n_adders = 0;

	McmWorker(Module *m, const McmConfig &config) : module(m), sigmap(m), config(config) {}

	SigSpec shl(SigSpec sig, int n, int w, bool is_signed)
	{
		SigSpec result;
		if (n > 0)
			result.append(SigSpec(State::S0, n));
		result.append(sig);
		result.extend_u0(w, is_signed);
		return result;
	}

	bool decode_multiplier(Cell *cell, SigSpec &input, UnsignedContainer &magnitude, bool &is_signed, bool &is_negative)
	{
		if (cell->type != ID($mul) || cell->has_keep_attr())
			return false;

		SigSpec sig_a = sigmap(cell->getPort(ID::A));
		SigSpec sig_b = sigmap(cell->getPort(ID::B));
		bool a_signed = cell->getParam(ID::A_SIGNED).as_bool();
		bool b_signed = cell->getParam(ID::B_SIGNED).as_bool();
		if (a_signed != b_signed)
			return false;
		is_signed = a_signed;

		Const constant;
		if (sig_b.is_fully_const() && !sig_a.is_fully_const()) {
			input = sig_a;
			constant = sig_b.as_const();
		} else if (sig_a.is_fully_const() && !sig_b.is_fully_const()) {
			input = sig_b;
			constant = sig_a.as_const();
		} else {
			return false;
		}
		if (!constant.is_fully_def())
			return false;

		int undef_bit_pos_a = -1;
		BigInteger coefficient  = const2big(constant, is_signed, undef_bit_pos_a);
		if (undef_bit_pos_a != -1) {
			log_debug("Skipping constant multiplier %s: has undefined in pos %d.\n",
				cell, undef_bit_pos_a);
			return false;
		}
		is_negative = coefficient.getSign() == BigInteger::negative;
		magnitude = coefficient.getMagnitude();
		if (magnitude == 0 || magnitude == 1)
			return false;
		if (oddify(magnitude) == 1)
			return false;
		return config.min_const <= 0 || !(magnitude < uint64_t(config.min_const));
	}

	McmGroupMap collect_groups()
	{
		McmGroupMap groups;
		for (auto cell : module->selected_cells()) {
			SigSpec input;
			UnsignedContainer magnitude;
			bool is_signed;
			bool is_negative;
			if (!decode_multiplier(cell, input, magnitude, is_signed, is_negative))
				continue;

			auto key = std::make_pair(input, is_signed);
			auto &group = groups[key];
			if (group.items.empty()) {
				group.input = input;
				group.is_signed = is_signed;
				group.is_negative = is_negative;
			}
			group.items.push_back(McmItem{cell, magnitude, is_signed, is_negative});
		}
		return groups;
	}

	static bool needs_neg(const McmPlan &plan, const McmItem &item)
	{
		return item.is_negative && !plan.negated.count(oddify(item.magnitude));
	}

	bool select_active_items(const McmGroup &group, const AdderGraph &graph, McmPlan &plan)
	{
		auto &depths = plan.depths;
		depths[1] = 0;
		std::function<int(const UnsignedContainer &)> depth_of = [&](const UnsignedContainer &value) {
			if (depths.count(value))
				return depths.at(value);
			const auto &op = graph.operations().at(value);
			return depths[value] = 1 + std::max(depth_of(op.u), depth_of(op.v));
		};
		for (int i = 0; i < GetSize(group.items); i++) {
			UnsignedContainer odd = oddify(group.items[i].magnitude);
			int depth = depth_of(odd) + (group.items[i].is_negative ? 1 : 0);
			if (config.max_depth.has_value() && depth > config.max_depth) {
				log_debug("Skipping constant multiplier %s: output negation exceeds depth %d.\n",
					group.items[i].cell, config.max_depth.value());
				continue;
			}
			plan.active_items.push_back(i);
		}
		return !plan.active_items.empty();
	}

	void prune_graph(const McmGroup &group, const AdderGraph &graph, McmPlan &plan)
	{
		std::set<UnsignedContainer> live_values;
		std::function<void(const UnsignedContainer &)> mark_live = [&](const UnsignedContainer &value) {
			if (value == 1 || live_values.count(value))
				return;
			live_values.insert(value);
			log_assert(graph.operations().count(value));
			const auto &op = graph.operations().at(value);
			mark_live(op.u);
			mark_live(op.v);
			plan.ops.push_back(op);
		};
		for (int i : plan.active_items)
			mark_live(oddify(group.items[i].magnitude));
	}

	bool to_subtraction(AOp &op) const
	{
		if (op.cfg.sub)
			return true;
		BigUnsigned u = op.u.to_big_unsigned(), v = op.v.to_big_unsigned();
		for (int shift = config.min_shift; shift <= config.max_shift; shift++)
			for (AOpCfg cfg : {AOpCfg{shift, 0, 0, true}, AOpCfg{0, shift, 0, true}}) {
				UnsignedContainer raw = cfg.eval(u, v);
				if (oddify(raw) != op.res)
					continue;
				cfg.norm = shift_of(raw);
				op.cfg = cfg;
				return true;
			}
		return false;
	}

	// collects the nodes that have to be positive:
	//   pos(1), pos(n) if n is a positive output
	//   pos(u +- v) -> pos(u), pos(v)
	//   !pos(u - v) -> pos(u), pos(v), swapped to negate
	//   !pos(u + v) -> an operand may carry the sign
	std::set<UnsignedContainer> find_positive(const McmGroup &group, McmPlan &plan) const
	{
		std::set<UnsignedContainer> positive{1};
		// additions with no sign to flip
		for (AOp op : plan.ops)
			if (positive.count(op.u) && positive.count(op.v) && !to_subtraction(op))
				positive.insert(op.res);
		for (int i : plan.active_items)
			if (!group.items[i].is_negative)
				positive.insert(oddify(group.items[i].magnitude));

		for (auto it = plan.ops.rbegin(); it != plan.ops.rend(); ++it) {
			auto &op = *it;
			if (positive.count(op.res) || to_subtraction(op)) {
				positive.insert(op.u);
				positive.insert(op.v);
			}
		}
		return positive;
	}

	void mark_negated(const std::set<UnsignedContainer> &positive, McmPlan &plan) const
	{
		for (auto &op : plan.ops)
			if (!positive.count(op.res) && (op.cfg.sub || plan.negated.count(op.u) || plan.negated.count(op.v)))
				plan.negated.insert(op.res);
	}

	void propagate_widths(const McmGroup &group, McmPlan &plan)
	{
		for (int i : plan.active_items) {
			UnsignedContainer odd = oddify(group.items[i].magnitude);
			int shift = shift_of(group.items[i].magnitude);
			int need = std::max(1, GetSize(group.items[i].cell->getPort(ID::Y)) - shift);
			plan.demand[odd] = std::max(plan.demand[odd], need);
		}
		for (auto it = plan.ops.rbegin(); it != plan.ops.rend(); ++it) {
			auto &op = *it;
			log_assert(plan.demand.count(op.res));
			int width = plan.demand.at(op.res) + op.cfg.norm;
			plan.raw_width[op.res] = width;
			plan.demand[op.u] = std::max(plan.demand[op.u], std::max(1, width - op.cfg.su));
			plan.demand[op.v] = std::max(plan.demand[op.v], std::max(1, width - op.cfg.sv));
		}
	}

	void estimate_cost(const McmGroup &group, McmPlan &plan)
	{
		for (auto &op : plan.ops)
			plan.shared_cost += plan.raw_width.at(op.res);
		for (int i : plan.active_items) {
			auto &item = group.items[i];
			int width = GetSize(item.cell->getPort(ID::Y));
			int multiply_width = std::max(1, width - shift_of(item.magnitude));
			plan.independent_cost +=
					(long long)std::max(0, naf_weight(item.magnitude) - 1) * multiply_width;
			if (item.is_negative && item.magnitude != 0) {
				plan.shared_cost += width;
				plan.independent_cost += width;
			}
		}
	}

	bool is_profitable(const McmPlan &plan) const
	{
		if (config.force)
			return true;
		return plan.independent_cost != 0 &&
				(long double)plan.shared_cost * 100 <=
						(long double)plan.independent_cost * (100 - config.min_gain);
	}

	bool prepare_plan(const McmGroup &group, const AdderGraph &graph, McmPlan &plan)
	{
		if (!select_active_items(group, graph, plan))
			return false;
		prune_graph(group, graph, plan);
		auto positive = find_positive(group, plan);
		mark_negated(positive, plan);
		propagate_widths(group, plan);
		return true;
	}

	void emit_plan(McmGroup &group, const McmPlan &plan)
	{
		std::map<UnsignedContainer, SigSpec> nodes;
		log_assert(plan.demand.count(1));
		SigSpec input = group.input;
		input.extend_u0(plan.demand.at(1), group.is_signed);
		nodes.emplace(1, std::move(input));

		for (auto &op : plan.ops) {
			int width = plan.raw_width.at(op.res);
			SigSpec a = shl(nodes.at(op.u), op.cfg.su, width, group.is_signed);
			SigSpec b = shl(nodes.at(op.v), op.cfg.sv, width, group.is_signed);

			// a sub is swapped to negate it, an add takes the sign from its operands
			bool u_negated = plan.negated.contains(op.u), v_negated = plan.negated.contains(op.v);
			bool u_is_smaller = (op.u.to_big_unsigned() << op.cfg.su) < (op.v.to_big_unsigned() << op.cfg.sv);
			if (op.cfg.sub ? u_is_smaller != plan.negated.contains(op.res) : v_negated)
				std::swap(a, b);
			SigSpec y = module->addWire(NEW_ID, width);
			if (!op.cfg.sub && u_negated == v_negated)
				module->addAdd(NEW_ID, a, b, y, group.is_signed);
			else
				module->addSub(NEW_ID, a, b, y, group.is_signed);

			SigSpec normalized = y;
			if (op.cfg.norm > 0)
				normalized = y.extract(op.cfg.norm, width - op.cfg.norm);
			nodes.emplace(op.res, std::move(normalized));
		}
		n_adders += GetSize(plan.ops);

		for (int i : plan.active_items) {
			auto &item = group.items[i];
			UnsignedContainer odd = oddify(item.magnitude);
			int shift = shift_of(item.magnitude);
			log_assert(nodes.count(odd));
			SigSpec output = item.cell->getPort(ID::Y);
			SigSpec value = shl(nodes.at(odd), shift, GetSize(output), group.is_signed);
			if (needs_neg(plan, item)) {
				SigSpec negated = module->addWire(NEW_ID, GetSize(output));
				module->addNeg(NEW_ID, value, negated, group.is_signed);
				value = negated;
				n_adders++;
			}
			module->connect(output, value);
			module->remove(item.cell);
			n_muls++;
		}
	}

	void process_group(McmGroup &group)
	{
		IntSet targets;
		for (auto &item : group.items) {
			targets.insert(item.magnitude);
		}

		SearchResult result;
		SearchParams params{config, targets};
		HcubSearch search(params);
		result = search.search();
		AdderGraphStatus status = result.status;
		if (status != AdderGraphStatus::Success) {
			if (status == AdderGraphStatus::BudgetExhausted)
				log("  mcm: search budget of %lld exhausted for %d constant(s), skipping.\n",
						config.work_budget, GetSize(group.items));
			else if (status == AdderGraphStatus::NodeLimit)
				log("  mcm: maximum node count %d reached for %d constant(s), skipping.\n",
						config.max_nodes, GetSize(group.items));
			else if (config.max_depth.has_value())
				log("  mcm: no adder graph within depth %d for %d constant(s), skipping.\n",
						config.max_depth.value(), GetSize(group.items));
			else
				log("  mcm: no adder graph within the shift limits for %d constant(s), skipping.\n",
						GetSize(group.items));
			return;
		}

		McmPlan plan;
		if (!prepare_plan(group, result.graph, plan))
			return;
		emit_plan(group, plan);
		n_groups++;

		int negations = 0, depth = 0;
		for (int i : plan.active_items) {
			int negation = needs_neg(plan, group.items[i]) ? 1 : 0;
			negations += negation;
			depth = std::max(depth, plan.depths.at(oddify(group.items[i].magnitude)) + negation);
		}
		log("  mcm: %d constant multiplier(s) sharing one operand -> %d adder(s), depth %d, "
				"estimated bit cost %lld (independent %lld).\n", GetSize(plan.active_items),
				GetSize(plan.ops) + negations, depth, plan.shared_cost, plan.independent_cost);
	}

	void run()
	{
		auto groups = collect_groups();
		for (auto &entry : groups)
			process_group(entry.second);
	}
};

struct McmPass : public Pass {
	McmPass() : Pass("mcm", "replace constant multipliers with shared adder graphs") {}

	void help() override
	{
		log("\n");
		log("    mcm [options] [selection]\n");
		log("\n");
		log("Replaces $mul cells having a constant operand with a shared graph of shifts,\n");
		log("additions and subtractions \n");
		log("\n");
		log("    -depth <n>\n");
		log("        maximum adder depth of the graph (default: None). Lower bounds delay at\n");
		log("        the cost of possibly more adders.\n");
		log("\n");
		log("    -max_shift <n>\n");
		log("        largest shift considered in an A-operation (default: 32).\n");
		log("\n");
		log("    -min_shift <n>\n");
		log("        smallest relative input shift in an A-operation (default: 0).\n");
		log("        One input remains unshifted; output normalization is unrestricted.\n");
		log("\n");
		log("    -max_nodes <n>\n");
		log("        maximum number of nodes (default: 64).\n");
		log("\n");
		log("    -min_const <n>\n");
		log("        skip constants whose magnitude is below <n> (default: 3).\n");
		log("\n");
		log("    -search_budget <n>\n");
		log("        maximum search work per operand group (default: 200000000).\n");
		log("        Counts candidate operations and heuristic checks, including\n");
		log("        precomputation. Exhausted groups are left unchanged.\n");
		log("\n");
	}

	void execute(std::vector<std::string> args, RTLIL::Design *design) override
	{
		log_header(design, "Executing MCM pass (constant-multiplication adder graphs).\n");

		McmConfig config;
		size_t argidx;
		for (argidx = 1; argidx < args.size(); argidx++) {
			if (args[argidx] == "-depth" && argidx + 1 < args.size()) {
				config.max_depth = atoi(args[++argidx].c_str());
				if (config.max_depth.has_value() && config.max_depth < 1)
					log_cmd_error("mcm: -depth must be >= 1\n");
				continue;
			}
			if (args[argidx] == "-max_shift" && argidx + 1 < args.size()) {
				config.max_shift = atoi(args[++argidx].c_str());
				if (config.max_shift < 0)
					log_cmd_error("mcm: -max_shift must be >= 0\n");
				continue;
			}
			if (args[argidx] == "-min_shift" && argidx + 1 < args.size()) {
				config.min_shift = atoi(args[++argidx].c_str());
				if (config.min_shift < 0)
					log_cmd_error("mcm: -min_shift must be >= 0\n");
				continue;
			}
			if (args[argidx] == "-max_nodes" && argidx + 1 < args.size()) {
				config.max_nodes = atoi(args[++argidx].c_str());
				if (config.max_nodes < 1)
					log_cmd_error("mcm: -max_nodes must be >= 1\n");
				continue;
			}
			if (args[argidx] == "-min_const" && argidx + 1 < args.size()) {
				config.min_const = atoi(args[++argidx].c_str());
				continue;
			}
			if (args[argidx] == "-search_budget" && argidx + 1 < args.size()) {
				config.work_budget = atoll(args[++argidx].c_str());
				if (config.work_budget < 1)
					log_cmd_error("mcm: -search_budget must be >= 1\n");
				continue;
			}
			break;
		}
		if (config.min_shift > config.max_shift)
			log_cmd_error("mcm: -min_shift must be <= -max_shift\n");
		extra_args(args, argidx, design);

		int total_groups = 0;
		int total_muls = 0;
		int total_adders = 0;
		for (auto module : design->selected_modules()) {
			if (module->get_blackbox_attribute())
				continue;
			McmWorker worker(module, config);
			worker.run();
			if (worker.n_muls)
				log("Module %s: replaced %d constant multiplier(s) in %d group(s) "
					"with %d adder(s).\n", module, worker.n_muls, worker.n_groups, worker.n_adders);
			total_groups += worker.n_groups;
			total_muls += worker.n_muls;
			total_adders += worker.n_adders;
		}
		if (total_muls)
			log("Replaced %d constant multiplier(s) in %d group(s) with %d adder(s).\n",
					total_muls, total_groups, total_adders);
		else
			log("No constant multipliers found to restructure.\n");
	}
} McmPass;

} // namespace Yosys
