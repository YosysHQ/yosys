#ifndef PEEPOPT_BMUX_H
#define PEEPOPT_BMUX_H

#include "kernel/matcher.h"

YOSYS_NAMESPACE_BEGIN

struct PeepoptBmuxMatch {
	Cell *bmux = nullptr;
	Cell *arith = nullptr;
};

struct PeepoptBmuxArith : MatchPattern<PeepoptBmuxArith, PeepoptBmuxMatch> {
	struct ArithmeticChoice {
		Cell *cell = nullptr;
		IdString constport = {};
		bool constport_signed = {};
		IdString varport = {};
		bool varport_signed = {};
	};

	bool did_something = {};
	vector<Cell *> bmux_cells = {};
	MatchIndex<SigBit, ArithmeticChoice> arithmetic_index = {};

	PeepoptBmuxArith(MatchContext &ctx, const vector<Cell *> &cells) : MatchPattern(ctx, &PeepoptBmuxArith::match_bmux)
	{
		for (auto cell : cells) {
			if (cell->type == ID($bmux)) {
				int select_width = GetSize(port(cell, ID::S));
				if (select_width == 0)
					continue;
				if (param(cell, ID::WIDTH).as_int() <= 0)
					continue;
				if (select_width >= 8 * (int)sizeof(int) - 1)
					continue;

				bmux_cells.push_back(cell);
				continue;
			}
			if (cell->type.in(ID($add), ID($sub), ID($mul)) && !port(cell, ID::Y).empty()) {
				for (IdString constport : {ID::A, ID::B}) {
					if (port(cell, constport).empty())
						continue;
					if (!port(cell, constport).is_fully_def())
						continue;
					IdString varport = (constport == ID::A ? ID::B : ID::A);
					if (port(cell, varport).is_fully_const())
						continue;

					bool varport_signed = param(cell, varport == ID::A ? ID::A_SIGNED : ID::B_SIGNED).as_bool();
					bool constport_signed = param(cell, constport == ID::A ? ID::A_SIGNED : ID::B_SIGNED).as_bool();
					arithmetic_index.add(port(cell, ID::Y)[0], {cell, constport, constport_signed, varport, varport_signed});
				}
			}
		}
	}

	void match_bmux(const Match &m)
	{
		match_each(m, bmux_cells, &Match::bmux, &PeepoptBmuxArith::match_arithmetic);
	}

	void match_arithmetic(const Match &m)
	{
		Cell *bmux = m.bmux;
		int width = param(bmux, ID::WIDTH).as_int();
		SigSpec bmux_s = port(bmux, ID::S);
		int s_width = GetSize(bmux_s);
		for (const auto &[arith, constport, constport_signed, varport, varport_signed] : candidates(arithmetic_index.find(bmux_s[0]))) {
			SigSpec output = port(arith, ID::Y);
			if (GetSize(output) < s_width || output.extract(0, s_width) != bmux_s)
				continue;

			Const constant = port(arith, constport).as_const();
			SigSpec var_operand = arith->getPort(varport);
			int new_s_width = min(GetSize(var_operand), s_width);
			SigSpec new_select = var_operand.extract(0, new_s_width);
			auto operation = arith->type == ID($add) ? RTLIL::const_add : (arith->type == ID($sub) ? RTLIL::const_sub : RTLIL::const_mul);
			SigSpec old_data = bmux->getPort(ID::A);
			SigSpec new_data;
			for (int i = 0; i < (1 << new_s_width); i++) {
				Const new_position(i, new_s_width);
				Const old_position;
				if (arith->type == ID($sub) && varport == ID::B)
					old_position = operation(constant, new_position, constport_signed, varport_signed, s_width);
				else
					old_position = operation(new_position, constant, varport_signed, constport_signed, s_width);
				new_data.append(old_data.extract(old_position.as_int() * width, width));
			}
			log("%s pattern in %s: bmux=%s, %s=%s\n", "bmuxarith", module, bmux, arith->type, arith);
			bmux->setPort(ID::A, new_data);
			bmux->setPort(ID::S, new_select);
			bmux->setParam(ID::S_WIDTH, new_s_width);
			did_something = true;
			denylist(bmux);
			Match n = m;
			n.arith = arith;
			accept(n);
			return;
		}
	}
};

YOSYS_NAMESPACE_END

#endif
