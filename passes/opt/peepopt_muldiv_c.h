//
// Authored by Akash Levy and Alain Dargelas of Silimate, Inc. under ISC license.
// Transforms mul->div into const->mul when b and c are divisible constants:
// y = (a * b_const) / c_const   ===>   a * eval(b_const / c_const)
//

#ifndef PEEPOPT_MULDIV_C_H
#define PEEPOPT_MULDIV_C_H

#include "kernel/matcher.h"

YOSYS_NAMESPACE_BEGIN

struct PeepoptMuldivCMatch
{
	SigSpec a = {};
	SigSpec b_const = {};
	SigSpec mul_y = {};
	Cell *mul = nullptr;
	Cell *div = nullptr;
};

struct PeepoptMuldivC : MatchPattern<PeepoptMuldivC, PeepoptMuldivCMatch>
{
	bool did_something = {};

	vector<Cell*> mul_cells = {};
	MatchIndex<SigSpec> div_index = {};

	PeepoptMuldivC(MatchContext &ctx, const vector<Cell*> &cells) : MatchPattern(ctx, &PeepoptMuldivC::match_mul)
	{
		for (auto cell : cells) {
			// Select multiplier
			if (cell->type == ID($mul))
				mul_cells.push_back(cell);
			// Select div of form (a * b_const) / c_const
			if (cell->type == ID($div))
				div_index.add(remove_bottom_padding(port(cell, ID::A)), cell);
		}
	}

	// Helper function, removes LSB 0s
	static SigSpec remove_bottom_padding(SigSpec sig)
	{
		int i = 0;
		for (; i < sig.size() - 1 && sig[i] == State::S0; i++);
		return sig.extract(i, sig.size() - i);
	}

	void match_mul(const Match &m)
	{
		match_each(m, mul_cells, &Match::mul, &PeepoptMuldivC::code_operands);
	}

	void code_operands(const Match &m)
	{
		Match n = m;
		// Get multiplier signals
		n.a = port(n.mul, ID::A);
		n.b_const = port(n.mul, ID::B);
		n.mul_y = port(n.mul, ID::Y);

		// Fanout of each multiplier Y bit should be 1 (no bit-split)
		if (nusers(n.mul_y) != 2)
			return;

		// A and B can be interchanged
		match_div(n);
		if (unwinding())
			return;
		std::swap(n.a, n.b_const);
		match_div(n);
	}

	bool div_by_const(const Match &m, Cell *div) const
	{
		// Check that b_const and c_const is constant
		return m.b_const.is_fully_const() && port(div, ID::B).is_fully_const() &&
				param(div, ID::A_SIGNED).as_bool() == param(m.mul, ID::A_SIGNED).as_bool();
	}

	void match_div(const Match &m)
	{
		match_each(m, div_index.find(m.mul_y), &PeepoptMuldivC::div_by_const, &Match::div, &PeepoptMuldivC::code_rewire);
	}

	void code_rewire(const Match &m)
	{
		// Get div signals
		SigSpec div_a = port(m.div, ID::A);
		Const c_const = port(m.div, ID::B).as_const();
		SigSpec div_y = port(m.div, ID::Y);

		// Get offset of multiplier result chunk in divider
		int offset = GetSize(div_a) - GetSize(m.mul_y);

		// Check that there are only zeros before offset
		if (offset < 0 || !div_a.extract(0, offset).is_fully_zero())
			return;

		// Same for mul and div
		bool is_signed = param(m.div, ID::B_SIGNED).as_bool();
		Const b_const_shifted = SigSpec({m.b_const, SigSpec(State::S0, offset)}).as_const();

		// Check for potential multiplier overflow
		if (b_const_shifted.get_min_size(is_signed) + GetSize(m.a) > GetSize(m.mul_y))
			return;

		// Extra bit for min / -1
		int ratio_width = GetSize(b_const_shifted) + 1;

		// Check that b is divisible by c, undef if c is zero
		if (!RTLIL::const_mod(b_const_shifted, c_const, is_signed, is_signed, ratio_width).is_fully_zero())
			return;

		// Compress the width to fit the value
		Const const_ratio = RTLIL::const_div(b_const_shifted, c_const, is_signed, is_signed, ratio_width);
		const_ratio.compress(is_signed);

		// Rewire to only keep multiplier
		m.mul->setPort(ID::A, m.a);
		m.mul->setPort(ID::B, const_ratio);
		m.mul->setPort(ID::Y, div_y);

		// Remove divider
		autoremove(m.div);

		// Log, fixup, accept
		log("muldiv_const pattern in %s: mul=%s, div=%s\n", module, m.mul, m.div);
		m.mul->fixup_parameters();
		did_something = true;
		accept(m);
	}
};

YOSYS_NAMESPACE_END

#endif
