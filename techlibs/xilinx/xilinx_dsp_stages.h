#ifndef XILINX_DSP_STAGES_H
#define XILINX_DSP_STAGES_H

#include "techlibs/common/dsp_ff.h"

YOSYS_NAMESPACE_BEGIN

template <typename Pattern>
bool xilinx_dsp_preadder_fits(const Pattern &pm, Cell *cell, const SigSpec &sig, int width)
{
	auto range = [](int size, bool is_signed) -> std::pair<int64_t, int64_t> {
		if (size == 0)
			return {0, 0};
		if (is_signed)
			return {-(int64_t(1) << (size-1)), (int64_t(1) << (size-1)) - 1};
		return {0, (int64_t(1) << size) - 1};
	};

	bool is_signed = pm.param(cell, ID::A_SIGNED).as_bool();
	if (pm.param(cell, ID::B_SIGNED).as_bool() != is_signed)
		return false;
	auto [a_low, a_high] = range(GetSize(pm.port(cell, ID::A)), is_signed);
	auto [b_low, b_high] = range(GetSize(pm.port(cell, ID::B)), is_signed);
	int64_t low = a_low + (cell->type == ID($add) ? b_low : -b_high);
	int64_t high = a_high + (cell->type == ID($add) ? b_high : -b_low);

	int y_size = GetSize(pm.port(cell, ID::Y));
	if (y_size >= width)
		return true;
	bool y_signed = sig[y_size] == sig[y_size-1];
	if (!y_signed && sig[y_size] != State::S0)
		return false;
	auto [y_low, y_high] = range(y_size, y_signed);
	return low >= y_low && high <= y_high;
}

template <typename Pattern>
bool xilinx_dsp_on_other_port(const Pattern &pm, Cell *cell, const SigSpec &sig, IdString portname)
{
	pool<SigBit> bits = sig.to_sigbit_pool();
	for (auto &conn : cell->connections())
		if (conn.first != portname)
			for (auto bit : pm.port(cell, conn.first))
				if (bits.count(bit))
					return true;
	return false;
}

template <typename Pattern>
bool xilinx_dsp_sum_private(const Pattern &pm, Cell *ff, const SigSpec &sig, Cell *dsp, IdString portname)
{
	if (!ff)
		return !xilinx_dsp_on_other_port(pm, dsp, sig, portname);
	SigSpec ffQ = pm.port(ff, ID::Q);
	SigSpec Q = pm.port(ff, ID::D).extract(sig, &ffQ);
	return pm.nusers(Q) == 2 &&
			!xilinx_dsp_on_other_port(pm, ff, sig, ID::D) &&
			!xilinx_dsp_on_other_port(pm, ff, Q, ID::Q) &&
			!xilinx_dsp_on_other_port(pm, dsp, Q, portname);
}

// Stages shared by the DSP48E1 and DSP48A patterns

template <typename Pattern>
void xilinx_dsp_code_ffM(Pattern &pm, const typename Pattern::Match &m)
{
	using Match = typename Pattern::Match;
	Match n = m;
	if (pm.param(n.dsp, ID::MREG).as_int() == 0 && pm.nusers(n.sigM) == 2) {
		pm.ff_index.absorb_out(pm, n, &Match::ffM, &Match::sigM);
	}
	n.sigP = n.sigM;
	pm.match_postAdd(n);
}

template <typename Pattern>
void xilinx_dsp_match_postAdd(Pattern &pm, const typename Pattern::Match &m, bool z_mux_unused)
{
	using Match = typename Pattern::Match;
	if (z_mux_unused) {
		MatchFrame frame(pm.ctx);
		for (auto &[postAdd, AB] : pm.candidates(pm.postAdd_index.find(m.sigP[0]))) {
			if (GetSize(pm.port(postAdd, AB)) < GetSize(m.sigP))
				continue;
			if (pm.port(postAdd, AB).extract(0, GetSize(m.sigP)) != m.sigP)
				continue;
			// Check that remainder of AB is a sign- or zero-extension
			if (!dsp_is_extension_of(pm.port(postAdd, AB), m.sigP))
				continue;
			Match n = m;
			n.postAdd = postAdd;
			n.postAddAB = AB;
			if (pm.descend(frame, postAdd, &Pattern::code_postAdd, n))
				return;
		}
	}
	pm.match_none(m, &Match::postAdd, &Pattern::code_postAdd);
}

template <typename Pattern>
void xilinx_dsp_code_postAdd(Pattern &pm, const typename Pattern::Match &m)
{
	typename Pattern::Match n = m;
	if (n.postAdd) {
		n.sigC = pm.port(n.postAdd, n.postAddAB == ID::A ? ID::B : ID::A);
		n.sigP = pm.port(n.postAdd, ID::Y);
	}
	pm.code_ffP(n);
}

template <typename Pattern>
void xilinx_dsp_code_ffP(Pattern &pm, const typename Pattern::Match &m)
{
	using Match = typename Pattern::Match;
	Match n = m;
	if (pm.param(n.dsp, ID::PREG).as_int() == 0) {
		if (pm.nusers(n.sigP) == 2) {
			pm.ff_index.absorb_out(pm, n, &Match::ffP, &Match::sigP);
		}
	}
	pm.match_postAddMux(n);
}

template <typename Pattern>
void xilinx_dsp_match_postAddMux(Pattern &pm, const typename Pattern::Match &m)
{
	using Match = typename Pattern::Match;
	if (m.postAdd && m.ffP) {
		MatchFrame frame(pm.ctx);
		for (auto &[postAddMux, AB] : pm.candidates(pm.postAddMux_index.find({m.sigP, m.sigC}))) {
			Match n = m;
			n.postAddMux = postAddMux;
			n.postAddMuxAB = AB;
			if (pm.descend(frame, postAddMux, &Pattern::code_postAddMux, n))
				return;
		}
	}
	pm.match_none(m, &Match::postAddMux, &Pattern::code_postAddMux);
}

YOSYS_NAMESPACE_END

#endif
