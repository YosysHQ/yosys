#include <gtest/gtest.h>

#include <vector>

#include "kernel/srcpool.h"
#include "kernel/yosys.h"
#include "perfHelpers.h"

YOSYS_NAMESPACE_BEGIN

namespace {

const int file_count = 50;
const int set_size = 16;

uint32_t next_rand(uint32_t &state)
{
	state = state * 1664525u + 1013904223u;
	return state >> 8;
}

struct PhaseTimer {
	std::chrono::steady_clock::time_point begin = std::chrono::steady_clock::now();
	std::chrono::steady_clock::time_point start = begin;

	void stop(const char *name, size_t ops)
	{
		auto now = std::chrono::steady_clock::now();
		double phase_ms = ms(now - start);
		printf("[ PERF     ] %-14s ops=%-9zu total_ms=%-8.2f ns_per_op=%.1f\n",
				name, ops, phase_ms, 1e6 * phase_ms / (double)ops);
		start = now;
	}
};

struct MergeInputs {
	std::vector<SrcRef> singles = {};
	std::vector<SrcRef> bigs = {};
	std::vector<SrcRef> big_members = {};
	std::vector<int> pair_a = {};
	std::vector<int> pair_b = {};
	std::vector<int> big_a = {};
	std::vector<int> big_b = {};
};

std::vector<SrcRef> shuffled_singles(SrcPool &srcs, int location_count, uint32_t &rng)
{
	std::vector<IdString> files = {};
	for (int i = 0; i < file_count; i++)
		files.push_back(srcs.file(stringf("rtl/perf_block_%d.v", i)));

	std::vector<SrcRef> singles = {};
	for (int i = 0; i < location_count; i++) {
		int line = i / file_count + 1;
		singles.push_back(srcs.add(srcs.location(files[i % file_count], line, 5, line, 23)));
	}
	for (size_t i = singles.size(); i > 1; i--)
		std::swap(singles[i - 1], singles[next_rand(rng) % i]);
	return singles;
}

MergeInputs make_inputs(SrcPool &srcs, int location_count)
{
	uint32_t rng = 12345;
	MergeInputs in = {};
	in.singles = shuffled_singles(srcs, location_count, rng);

	int big_count = location_count / set_size;
	for (int i = 0; i < big_count; i++) {
		std::vector<SrcRef> parts = {};
		for (int j = 0; j < set_size; j++)
			parts.push_back(in.singles[next_rand(rng) % in.singles.size()]);
		in.bigs.push_back(srcs.merge(parts));
		in.big_members.push_back(parts[next_rand(rng) % parts.size()]);
	}

	for (int i = 0; i < location_count; i++) {
		in.pair_a.push_back(next_rand(rng) % location_count);
		in.pair_b.push_back(next_rand(rng) % location_count);
	}
	for (int i = 0; i < big_count; i++) {
		in.big_a.push_back(next_rand(rng) % big_count);
		in.big_b.push_back(next_rand(rng) % big_count);
	}
	return in;
}

size_t merge_early_out(SrcPool &srcs, const MergeInputs &in, int rounds)
{
	size_t mismatches = 0;
	for (int round = 0; round < rounds; round++)
		for (SrcRef s : in.singles) {
			mismatches += !(srcs.merge(SrcRef::Null, s) == s);
			mismatches += !(srcs.merge(s, s) == s);
		}
	return mismatches;
}

size_t merge_subset(SrcPool &srcs, const MergeInputs &in, int rounds)
{
	size_t mismatches = 0;
	for (int round = 0; round < rounds; round++)
		for (size_t i = 0; i < in.bigs.size(); i++) {
			mismatches += !(srcs.merge(in.bigs[i], in.big_members[i]) == in.bigs[i]);
			mismatches += !(srcs.merge(in.big_members[i], in.bigs[i]) == in.bigs[i]);
		}
	return mismatches;
}

size_t merge_pairs(SrcPool &srcs, const std::vector<SrcRef> &refs, const std::vector<int> &lhs, const std::vector<int> &rhs, int rounds)
{
	size_t checksum = 0;
	for (int round = 0; round < rounds; round++)
		for (size_t i = 0; i < lhs.size(); i++)
			checksum += srcs.locations(srcs.merge(refs[lhs[i]], refs[rhs[i]])).size();
	return checksum;
}

SrcRef merge_chain(SrcPool &srcs, const MergeInputs &in, int chain_length)
{
	SrcRef acc = SrcRef::Null;
	for (int i = 0; i < chain_length; i++)
		acc = srcs.merge(acc, in.singles[i]);
	return acc;
}

}

TEST(SrcPoolPerf, opt_pass_merges)
{
	int location_count = env_int("YOSYS_SRCPOOL_PERF_LOCS", 20000);
	int rounds = env_int("YOSYS_SRCPOOL_PERF_ROUNDS", 5);
	int chain_length = env_int("YOSYS_SRCPOOL_PERF_CHAIN", 2000);

	ASSERT_GE(location_count, set_size);
	ASSERT_LE(chain_length, location_count);

	TwinePool twines = {};
	SrcPool srcs(twines);
	MergeInputs in = make_inputs(srcs, location_count);
	size_t big_count = in.bigs.size();
	size_t mismatches = 0;
	size_t checksum = 0;
	PhaseTimer timer = {};

	mismatches += merge_early_out(srcs, in, rounds);
	timer.stop("early_out", in.singles.size() * 2 * rounds);

	mismatches += merge_subset(srcs, in, rounds);
	timer.stop("subset", big_count * 2 * rounds);

	checksum += merge_pairs(srcs, in.singles, in.pair_a, in.pair_b, 1);
	timer.stop("union_new", location_count);

	checksum += merge_pairs(srcs, in.singles, in.pair_b, in.pair_a, rounds);
	timer.stop("union_existing", (size_t)location_count * rounds);

	checksum += merge_pairs(srcs, in.bigs, in.big_a, in.big_b, rounds);
	timer.stop("big_union", big_count * rounds);

	SrcRef chain = merge_chain(srcs, in, chain_length);
	timer.stop("chain", chain_length);

	EXPECT_EQ(mismatches, 0u);
	EXPECT_EQ(srcs.locations(chain).size(), (size_t)chain_length);

	printf("[ PERF     ] locs=%d rounds=%d chain=%d pool_size=%zu checksum=%zu total_ms=%.1f peak_rss_mb=%.1f\n",
			location_count, rounds, chain_length, srcs.size(), checksum,
			ms(std::chrono::steady_clock::now() - timer.begin), mb(peak_rss_bytes()));
	fflush(stdout);
}

YOSYS_NAMESPACE_END
