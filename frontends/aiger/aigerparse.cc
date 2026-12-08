/*
 *  yosys -- Yosys Open SYnthesis Suite
 *
 *  Copyright (C) 2012  Claire Xenia Wolf <claire@yosyshq.com>
 *                2019  Eddie Hung <eddie@fpgeh.com>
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

// [[CITE]] The AIGER And-Inverter Graph (AIG) Format Version 20071012
// Armin Biere. The AIGER And-Inverter Graph (AIG) Format Version 20071012. Technical Report 07/1, October 2011, FMV Reports Series, Institute for Formal Models and Verification, Johannes Kepler University, Altenbergerstr. 69, 4040 Linz, Austria.
// http://fmv.jku.at/papers/Biere-FMV-TR-07-1.pdf

// https://stackoverflow.com/a/46137633
#ifdef _MSC_VER
#include <stdlib.h>
#define __builtin_bswap32 _byteswap_ulong
#elif defined(__APPLE__)
#include <libkern/OSByteOrder.h>
#define __builtin_bswap32 OSSwapInt32
#endif
#ifndef __STDC_FORMAT_MACROS
#define __STDC_FORMAT_MACROS
#endif
#include <inttypes.h>

#include "kernel/yosys.h"
#include "kernel/sigtools.h"
#include "kernel/newcelltypes.h"
#include "aigerparse.h"

YOSYS_NAMESPACE_BEGIN

inline int32_t from_big_endian(int32_t i32) {
#if __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
	return __builtin_bswap32(i32);
#elif __BYTE_ORDER__ == __ORDER_BIG_ENDIAN__
	return i32;
#else
#error "Unknown endianness"
#endif
}

#define log_debug2(...) ;
//#define log_debug2(...) log_debug(__VA_ARGS__)

struct ConstEvalAig
{
	RTLIL::Module *module;
	dict<RTLIL::SigBit, RTLIL::State> values_map;
	dict<RTLIL::SigBit, RTLIL::Cell*> sig2driver;
	dict<SigBit, pool<RTLIL::SigBit>> sig2deps;
	pool<RTLIL::SigBit> deps;

	ConstEvalAig(RTLIL::Module *module) : module(module)
	{
		for (auto &it : module->cells_) {
			if (!yosys_celltypes.cell_known(it.second->type))
				continue;
			for (auto &it2 : it.second->connections())
				if (yosys_celltypes.cell_output(it.second->type, it2.first)) {
					auto r = sig2driver.insert(std::make_pair(it2.second, it.second));
					log("sig2driver: %s <- %s\n", it2.second.as_wire()->name, it.second->name);
					log_assert(r.second);
				}
		}
	}

	void clear()
	{
		values_map.clear();
		sig2deps.clear();
		deps.clear();
	}

	void set(RTLIL::SigBit sig, RTLIL::State value)
	{
		auto it = values_map.find(sig);
#ifndef NDEBUG
		if (it != values_map.end()) {
			RTLIL::State current_val = it->second;
			log_assert(current_val == value);
		}
#endif
		if (it != values_map.end())
			it->second = value;
		else
			values_map[sig] = value;
	}

	void set_incremental(RTLIL::SigSpec sig, RTLIL::Const value)
	{
		log_assert(GetSize(sig) == GetSize(value));

		for (int i = 0; i < GetSize(sig); i++) {
			auto it = values_map.find(sig[i]);
			if (it != values_map.end()) {
				RTLIL::State current_val = it->second;
				if (current_val != value[i])
					for (auto dep : sig2deps[sig[i]])
						values_map.erase(dep);
				it->second = value[i];
			}
			else
				values_map[sig[i]] = value[i];
		}
	}

	void compute_deps(RTLIL::SigBit output, const pool<RTLIL::SigBit> &inputs)
	{
		sig2deps[output].insert(output);
		deps.insert(output);

		if (sig2driver.count(output) == 0)
			return;

		RTLIL::Cell *cell = sig2driver.at(output);
		RTLIL::SigBit sig_a = cell->getPort(ID::A);

		bool contains_a = std::all_of(sig2deps[output].begin(), sig2deps[output].end(), [&](SigBit bit) {
			return sig2deps[sig_a].count(bit) > 0;
		});

		if (!contains_a) {
			// Reserve so that any invalidation that may occur does so here, and not mid insertion (below)
			sig2deps[sig_a].reserve(sig2deps[sig_a].size() + sig2deps[output].size());

			sig2deps[sig_a].insert(sig2deps[output].begin(), sig2deps[output].end());
			if (!inputs.count(sig_a))
				compute_deps(sig_a, inputs);
			else
				log("    found input %s\n", sig_a.wire->name);
		}

		if (cell->type == ID($_AND_)) {
			RTLIL::SigSpec sig_b = cell->getPort(ID::B);

			bool contains_b = std::all_of(sig2deps[output].begin(), sig2deps[output].end(), [&](SigBit bit) {
				return sig2deps[sig_b].count(bit) > 0;
			});

			if (!contains_b) {
				// Reserve so that any invalidation that may occur does so here, and not mid insertion (below)
				sig2deps[sig_b].reserve(sig2deps[sig_b].size() + sig2deps[output].size());

				sig2deps[sig_b].insert(sig2deps[output].begin(), sig2deps[output].end());
				if (!inputs.count(sig_b))
					compute_deps(sig_b, inputs);
				else
					log("    found input %s\n", sig_b.as_wire()->name);
			}
		}
		else if (cell->type != ID($_NOT_)) {
			log_abort();
		}
	}

	bool eval(RTLIL::Cell *cell)
	{
		RTLIL::SigBit sig_y = cell->getPort(ID::Y);
		if (values_map.count(sig_y))
			return true;

		RTLIL::SigBit sig_a = cell->getPort(ID::A);
		if (!eval(sig_a))
			return false;

		RTLIL::State eval_ret = RTLIL::Sx;
		if (cell->type == ID($_NOT_)) {
			if (sig_a == State::S0) eval_ret = State::S1;
			else if (sig_a == State::S1) eval_ret = State::S0;
		}
		else if (cell->type == ID($_AND_)) {
			if (sig_a == State::S0) {
				eval_ret = State::S0;
				goto eval_end;
			}

			{
				RTLIL::SigBit sig_b = cell->getPort(ID::B);
				if (!eval(sig_b))
					return false;
				if (sig_b == State::S0) {
					eval_ret = State::S0;
					goto eval_end;
				}

				if (sig_a != State::S1 || sig_b != State::S1)
					goto eval_end;

				eval_ret = State::S1;
			}
		}
		else log_abort();

eval_end:
		set(sig_y, eval_ret);
		return true;
	}

	bool eval(RTLIL::SigBit &sig)
	{
		auto it = values_map.find(sig);
		if (it != values_map.end()) {
			sig = it->second;
			return true;
		}

		RTLIL::Cell *cell = sig2driver.at(sig);
		if (!eval(cell))
			return false;

		it = values_map.find(sig);
		if (it != values_map.end()) {
			sig = it->second;
			return true;
		}

		return false;
	}
};

AigerReader::AigerReader(RTLIL::Design *design, std::istream &f, RTLIL::IdString module_name, RTLIL::IdString clk_name, std::string map_filename)
	: design(design), f(f), clk_name(clk_name), map_filename(map_filename), aiger_autoidx(design->twines().next_autoidx())
{
	module = new RTLIL::Module(design);
	module->name = module_name;
	if (design->module(module->name))
		log_error("Duplicate definition of module %s!\n", module);
}

void AigerReader::parse_aiger()
{
	std::string header;
	f >> header;
	if (header != "aag" && header != "aig")
		log_error("Unsupported AIGER file!\n");

	// Parse rest of header
	if (!(f >> M >> I >> L >> O >> A))
		log_error("Invalid AIGER header\n");

	// Optional values
	B = C = J = F = 0;
	if (f.peek() != ' ') goto end_of_header;
	if (!(f >> B)) log_error("Invalid AIGER header\n");
	if (f.peek() != ' ') goto end_of_header;
	if (!(f >> C)) log_error("Invalid AIGER header\n");
	if (f.peek() != ' ') goto end_of_header;
	if (!(f >> J)) log_error("Invalid AIGER header\n");
	if (f.peek() != ' ') goto end_of_header;
	if (!(f >> F)) log_error("Invalid AIGER header\n");
end_of_header:

	std::string line;
	std::getline(f, line); // Ignore up to start of next line, as standard
	// says anything that follows could be used for
	// optional sections

	log_debug("M=%u I=%u L=%u O=%u A=%u B=%u C=%u J=%u F=%u\n", M, I, L, O, A, B, C, J, F);

	design->scratchpad_set_int("read_aiger.inputs", I);
	design->scratchpad_set_int("read_aiger.outputs", O);

	line_count = 1;
	piNum = 0;
	flopNum = 0;

	if (header == "aag")
		parse_aiger_ascii();
	else if (header == "aig")
		parse_aiger_binary();
	else
		log_abort();

	RTLIL::Wire* n0 = aiger_wires.count(0) ? aiger_wires.at(0) : nullptr;
	if (n0)
		module->connect(n0, State::S0);

	// Parse footer (symbol table, comments, etc.)
	unsigned l1;
	std::string s;
	for (int c = f.peek(); c != EOF; c = f.peek(), ++line_count) {
		if (c == 'i' || c == 'l' || c == 'o' || c == 'b') {
			f.ignore(1);
			if (!(f >> l1 >> s))
				log_error("Line %u cannot be interpreted as a symbol entry!\n", line_count);

			if ((c == 'i' && l1 > inputs.size()) || (c == 'l' && l1 > latches.size()) || (c == 'o' && l1 > outputs.size()))
				log_error("Line %u has invalid symbol position!\n", line_count);

			std::string escaped_s = stringf("\\%s", s);
			RTLIL::Wire* wire;
			if (c == 'i')  {
				log_assert(l1 < inputs.size());
				wire = inputs[l1];
			} else if (c == 'l') {
				log_assert(l1 < latches.size());
				wire = latches[l1];
			} else if (c == 'o') {
				wire = module->wire(escaped_s);
				log_assert(l1 < outputs.size());
				if (wire) {
					// Could have been renamed by a latch
					module->swap_names(wire, outputs[l1]);
					module->connect(outputs[l1], wire);
					goto next;
				}
				wire = outputs[l1];
			} else if (c == 'b') {
				wire = bad_properties[l1];
			} else log_abort();

			module->rename(wire, design->twines().add(escaped_s));
		}
		else if (c == 'j' || c == 'f') {
			// TODO
		}
		else if (c == 'c') {
			f.ignore(1);
			if (f.peek() == '\r')
				f.ignore(1);
			if (f.peek() == '\n')
				break;
			// Else constraint (TODO)
		}
		else
			log_error("Line %u: cannot interpret first character '%c'!\n", line_count, c);
next:
		std::getline(f, line); // Ignore up to start of next line
	}

	post_process();
}

static uint32_t parse_xaiger_literal(std::istream &f)
{
	uint32_t l;
	f.read(reinterpret_cast<char*>(&l), sizeof(l));
	if (f.gcount() != sizeof(l))
#if defined(_WIN32) && defined(__MINGW32__)
		log_error("Offset %I64d: unable to read literal!\n", static_cast<int64_t>(f.tellg()));
#else
		log_error("Offset %" PRId64 ": unable to read literal!\n", static_cast<int64_t>(f.tellg()));
#endif
	return from_big_endian(l);
}

RTLIL::Wire* AigerReader::createWireIfNotExists(RTLIL::Module *module, unsigned literal)
{
	if (auto it = aiger_wires.find(literal); it != aiger_wires.end())
		return it->second;
	const unsigned variable = literal >> 1;
	RTLIL::Wire *wire = literal & 1 ? getOrCreateInvertedWire(module, variable) : getOrCreateNormalWire(module, variable);
	log("Creating wire %s\n", wire->name);
	aiger_wires[literal] = wire;
	return wire;
}

RTLIL::Wire* AigerReader::getOrCreateNormalWire(RTLIL::Module *module, unsigned variable)
{
	std::string name = stringf("$aiger%d$%d", aiger_autoidx, variable);
	if (RTLIL::Wire *wire = module->wire(name))
		return wire;
	return addVariableWire(module, std::move(name), variable);
}

RTLIL::Wire* AigerReader::getOrCreateInvertedWire(RTLIL::Module *module, unsigned variable)
{
	std::string name = stringf("$aiger%d$%db", aiger_autoidx, variable);
	if (RTLIL::Wire *wire = module->wire(name))
		return wire;
	RTLIL::Wire *inverted = addVariableWire(module, std::move(name), variable);
	RTLIL::Wire *normal = createWireIfNotExists(module, variable << 1);
	log_debug2("Creating %s = ~%s\n", inverted->name, normal->name);
	module->addNotGate(stringf("$not$aiger%d$%d", aiger_autoidx, variable), normal, inverted);
	return inverted;
}

RTLIL::Wire* AigerReader::addVariableWire(RTLIL::Module *module, std::string name, unsigned variable)
{
	log_debug2("Creating %s\n", name.c_str());
	RTLIL::Wire *wire = module->addWire(std::move(name));
	wire_to_variable[wire] = variable;
	return wire;
}

void AigerReader::parse_xaiger()
{
	std::string header;
	f >> header;
	if (header != "aag" && header != "aig")
		log_error("Unsupported AIGER file!\n");

	// Parse rest of header
	if (!(f >> M >> I >> L >> O >> A))
		log_error("Invalid AIGER header\n");

	// Optional values
	B = C = J = F = 0;

	std::string line;
	std::getline(f, line); // Ignore up to start of next line, as standard
	// says anything that follows could be used for
	// optional sections

	log_debug("M=%u I=%u L=%u O=%u A=%u\n", M, I, L, O, A);

	design->scratchpad_set_int("read_aiger.inputs", I);
	design->scratchpad_set_int("read_aiger.outputs", O);

	line_count = 1;
	piNum = 0;
	flopNum = 0;

	if (header == "aag")
		parse_aiger_ascii();
	else if (header == "aig")
		parse_aiger_binary();
	else
		log_abort();

	RTLIL::Wire* n0 = aiger_wires.count(0) ? aiger_wires.at(0) : nullptr;
	if (n0)
		module->connect(n0, State::S0);

	// Skip the symbol table (present after e.g. '&get -n'); XAIGER wires are positional
	std::string s;
	int c = f.get();
	while (c == 'i' || c == 'l' || c == 'o' || c == 'b') {
		std::getline(f, s);
		c = f.get();
	}
	if (c != 'c') // 'c'omment section (used for extensions)
		log_error("Line %u: cannot interpret first character '%c'!\n", line_count, c);
	if (f.peek() == '\n')
		f.get();

	dict<RTLIL::Cell*, std::vector<int>> lut_sources;
	std::vector<uint32_t> equivalences;
	bool got_equivalences = false;

	dict<uint32_t, uint32_t> choices;

	// Parse footer (comments, extensions)
	for (int c = f.get(); c != EOF; c = f.get()) {
		// XAIGER extensions
		if (c == 'm') { // LUT 'm'apping
			uint32_t dataSize = parse_xaiger_literal(f);
			uint32_t lutNum = parse_xaiger_literal(f);
			uint32_t lutSize = parse_xaiger_literal(f);
			log_debug("m: dataSize=%u lutNum=%u lutSize=%u\n", dataSize, lutNum, lutSize);
			ConstEvalAig ce(module);
			for (unsigned i = 0; i < lutNum; ++i) {
				uint32_t rootNodeID = parse_xaiger_literal(f);
				uint32_t cutLeavesM = parse_xaiger_literal(f);
				log_debug2("rootNodeID=%d cutLeavesM=%d\n", rootNodeID, cutLeavesM);
				RTLIL::Wire *output_sig = aiger_wires.at(rootNodeID << 1);
				log_assert(output_sig);
				uint32_t nodeID;
				RTLIL::SigSpec input_sig;
				for (unsigned j = 0; j < cutLeavesM; ++j) {
					nodeID = parse_xaiger_literal(f);
					log_debug2("\t%u\n", nodeID);
					if (nodeID == 0) {
						log_debug("\tLUT '$lut$aiger%d$%d' input %d is constant!\n", aiger_autoidx, rootNodeID, cutLeavesM);
						continue;
					}
					RTLIL::Wire *wire = aiger_wires.at(nodeID << 1);
					log_assert(wire);
					input_sig.append(wire);
				}
				// Reverse input order as fastest input is returned first
				input_sig.reverse();
				// TODO: Compute LUT mask from AIG in less than O(2 ** input_sig.size())
				ce.clear();
				ce.compute_deps(output_sig, input_sig.to_sigbit_pool());
				RTLIL::Const lut_mask(RTLIL::State::Sx, 1 << GetSize(input_sig));
				for (int j = 0; j < GetSize(lut_mask); ++j) {
					int gray = j ^ (j >> 1);
					ce.set_incremental(input_sig, RTLIL::Const{gray, GetSize(input_sig)});
					RTLIL::SigBit o(output_sig);
					bool success = ce.eval(o);
					log_assert(success);
					log_assert(o.wire == nullptr);
					lut_mask.set(gray, o.data);
				}
				RTLIL::Cell *output_cell = module->cell(stringf("$and$aiger%d$%d", aiger_autoidx, rootNodeID));
				log_assert(output_cell);
				module->remove(output_cell);
				RTLIL::Cell *lut = module->addLut(stringf("$lut$aiger%d$%d", aiger_autoidx, rootNodeID), input_sig, output_sig, std::move(lut_mask));

				auto sources_pool = pool<int>{};
				for (auto literal : ce.deps) {
					if (literal.is_wire()) {
						log_assert(wire_to_variable.find(literal) != wire_to_variable.end());
						sources_pool.insert(wire_to_variable.at(literal));
					}
				}

				auto sources = std::vector<int>{};
				for (auto source : sources_pool)
					sources.push_back(source);

				lut_sources[lut] = sources;
			}
		}
		else if (c == 'M') { // cell 'M'apping
			struct MappingCell {
				RTLIL::IdString type;
				RTLIL::IdString out;
				std::vector<RTLIL::IdString> ins;
			};
			std::vector<MappingCell> mapping_cells;

			/* uint32_t dataSize = */ (void)parse_xaiger_literal(f);
			uint32_t cellNum = parse_xaiger_literal(f);
			uint32_t instanceNum = parse_xaiger_literal(f);
			log_debug2("M: dataSize=%u cellNum=%u instanceNum=%u\n", dataSize, cellNum, instanceNum);

			for (unsigned i = 0; i < cellNum; ++i) {
				MappingCell mapping_cell{};
				auto cellName = std::string{}; // name of cell
				auto outPinName = std::string{}; // name of cell output pin
				std::getline(f, cellName, '\0');
				std::getline(f, outPinName, '\0');
				uint32_t inPinNum = parse_xaiger_literal(f);
				log_debug2("M: cellID=%u cellName=%s outPinName=%s inPinNum=%u\n", i, cellName, outPinName, inPinNum);
				mapping_cell.type = design->twines().add(RTLIL::escape_id(cellName));
				mapping_cell.out = design->twines().add(RTLIL::escape_id(outPinName));

				for (unsigned j = 0; j < inPinNum; ++j) {
					auto inPinName = std::string{};
					std::getline(f, inPinName, '\0');
					log_debug2("M:    inPinName=%s\n", inPinName);
					mapping_cell.ins.push_back(design->twines().add(RTLIL::escape_id(inPinName)));
				}

				if (!design->module(mapping_cell.type)) {
					auto module = design->addModule(mapping_cell.type);
					module->set_bool_attribute(ID::blackbox);
					module->addWire(mapping_cell.out)->port_output = true;
					for (unsigned j = 0; j < inPinNum; ++j) {
						module->addWire(mapping_cell.ins.at(j))->port_input = true;
					}
					module->fixup_ports();
				}

				mapping_cells.push_back(std::move(mapping_cell));
			}

			struct MappedCell {
				uint32_t instanceID;
				uint32_t cellID;
				uint32_t rootNodeID;
				RTLIL::Wire* output_sig;
				std::vector<RTLIL::Wire*> input_sigs;
			};
			std::vector<MappedCell> mapped_cells;

			for (unsigned i = 0; i < instanceNum; ++i) {
				uint32_t cellID = parse_xaiger_literal(f);
				uint32_t rootNodeID = parse_xaiger_literal(f);

				log_assert(cellID < cellNum);
				MappingCell &mapping_cell = mapping_cells.at(cellID);

				log("M: instanceID=%u cellID=%u outPort=%s rootNodeID=%u\n", i, cellID, design->twines().unescaped_str(mapping_cell.out), rootNodeID);

				RTLIL::Wire *output_sig = createWireIfNotExists(module, rootNodeID);
				log_assert(output_sig);

				MappedCell mapped_cell{};
				mapped_cell.instanceID = i;
				mapped_cell.cellID = cellID;
				mapped_cell.rootNodeID = rootNodeID;
				mapped_cell.output_sig = output_sig;

				for (unsigned j = 0; j < mapping_cell.ins.size(); ++j) {
					auto nodeID = parse_xaiger_literal(f);
					log("M:    inPort=%s nodeID=%u\n", design->twines().unescaped_str(mapping_cell.ins.at(j)), nodeID);
					RTLIL::Wire *input_sig = createWireIfNotExists(module, nodeID);
					log("M:        => %s\n", input_sig->name);
					mapped_cell.input_sigs.push_back(input_sig);
				}
				mapped_cells.push_back(mapped_cell);
			}

			// The above loop creates wires for literals if they did not exist in the input AIG, so it isn't safe to use ConstEvalAig there.
			for (auto& mapped_cell : mapped_cells) {
				MappingCell &mapping_cell = mapping_cells.at(mapped_cell.cellID);

				RTLIL::Cell *cell = module->addCell(stringf("$sc$aiger%d$%d", aiger_autoidx, mapped_cell.rootNodeID), mapping_cell.type);
				cell->set_bool_attribute(ID::abc9_cell);
				cell->setPort(mapping_cell.out, mapped_cell.output_sig);

				RTLIL::SigSpec input_sig;
				for (unsigned j = 0; j < mapping_cell.ins.size(); ++j) {
					cell->setPort(mapping_cell.ins.at(j), mapped_cell.input_sigs.at(j));
					input_sig.append(mapped_cell.input_sigs.at(j));
				}
				log("computing deps for cell %s instance %u\n", design->twines().unescaped_str(mapping_cells[mapped_cell.cellID].type), mapped_cell.instanceID);
				ConstEvalAig ce(module);
				ce.compute_deps(mapped_cell.output_sig, input_sig.to_sigbit_pool());
				log("done\n");

				std::string output_cell_name;
				if ((mapped_cell.rootNodeID & 1) == 0) { // uninverted
					output_cell_name = stringf("$and$aiger%d$%d", aiger_autoidx, mapped_cell.rootNodeID >> 1);
					RTLIL::Cell *output_cell = module->cell(output_cell_name);
					log_assert(output_cell);
					module->remove(output_cell);
				} else { // inverted
					output_cell_name = stringf("$not$aiger%d$%d", aiger_autoidx, mapped_cell.rootNodeID >> 1);
					RTLIL::Cell *output_cell = module->cell(output_cell_name);
					log_assert(output_cell);
					module->remove(output_cell);
				}

				auto sources_pool = pool<int>{};
				for (auto literal : ce.deps) {
					if (literal.is_wire()) {
						log_assert(wire_to_variable.find(literal) != wire_to_variable.end());
						sources_pool.insert(wire_to_variable.at(literal));
					}
				}

				auto sources = std::vector<int>{};
				for (auto source : sources_pool)
					sources.push_back(source);

				lut_sources[cell] = sources;
			}
		}
		else if (c == 'r') { // 'r'egister classes
			uint32_t dataSize = parse_xaiger_literal(f);
			flopNum = parse_xaiger_literal(f);
			log_debug("flopNum = %u\n", flopNum);
			log_assert(dataSize == (flopNum+1) * sizeof(uint32_t));
			mergeability.reserve(flopNum);
			for (unsigned i = 0; i < flopNum; i++)
				mergeability.emplace_back(parse_xaiger_literal(f));
		}
		else if (c == 's') { // register initial 's'tates
			uint32_t dataSize = parse_xaiger_literal(f);
			flopNum = parse_xaiger_literal(f);
			log_assert(dataSize == (flopNum+1) * sizeof(uint32_t));
			initial_state.reserve(flopNum);
			for (unsigned i = 0; i < flopNum; i++)
				initial_state.emplace_back(parse_xaiger_literal(f));
		}
		else if (c == 'n') { // 'n'ame
			parse_xaiger_literal(f);
			f >> s;
			log_debug("n: '%s'\n", s);
		}
		else if (c == 'h') { // 'h'ierarchy information
			f.ignore(sizeof(uint32_t)); // length
			uint32_t version = parse_xaiger_literal(f);
			log_assert(version == 1);
			uint32_t ciNum = parse_xaiger_literal(f);
			log_debug("ciNum = %u\n", ciNum);
			uint32_t coNum = parse_xaiger_literal(f);
			log_debug("coNum = %u\n", coNum);
			piNum = parse_xaiger_literal(f);
			log_debug("piNum = %u\n", piNum);
			uint32_t poNum = parse_xaiger_literal(f);
			log_debug("poNum = %u\n", poNum);
			uint32_t boxNum = parse_xaiger_literal(f);
			log_debug("boxNum = %u\n", boxNum);
			for (unsigned i = 0; i < boxNum; i++) {
				uint32_t boxInputs = parse_xaiger_literal(f);
				uint32_t boxOutputs = parse_xaiger_literal(f);
				uint32_t boxUniqueId = parse_xaiger_literal(f);
				log_assert(boxUniqueId > 0);
				uint32_t oldBoxNum = parse_xaiger_literal(f);
				IdString _type = module->twines().add(stringf("$__boxid%u", boxUniqueId));
				RTLIL::Cell* cell = module->addCell(stringf("$box%u", oldBoxNum), _type);
				cell->setPort(ID::i, SigSpec(State::S0, boxInputs));
				cell->setPort(ID::o, SigSpec(State::S0, boxOutputs));
				cell->attributes[ID::abc9_box_seq] = oldBoxNum;
				boxes.emplace_back(cell);
			}
		}
		else if (c == 'y') { // equivalence classes
			got_equivalences = true;

			uint32_t entryCount = parse_xaiger_literal(f) / sizeof(uint32_t);
			equivalences.clear();
			for (unsigned i = 0; i < entryCount; i++) {
				uint32_t entry;
				// Surprise! This is native-endian not big-endian.
				f.read(reinterpret_cast<char*>(&entry), sizeof(entry));
				equivalences.push_back(entry);
			}
		}
		else if (c == 'q' /* choices */) {
			/* uint32_t dataSize = */ (void)parse_xaiger_literal(f);
			uint32_t nPairs = parse_xaiger_literal(f);
			log("got 'q'\n");
			log("%u pairs\n", nPairs);

			for (unsigned i = 0; i < nPairs; i++) {
				uint32_t repr = parse_xaiger_literal(f);
				uint32_t node = parse_xaiger_literal(f);
				log("%u <=> %u\n", repr, node);
				choices.insert({repr, node});
			}
		}
		else if (c == 'a' /* 'a'dditional AIG */ || c == 'i' /* 'i'nput arrival times */ || c == 'o' /* 'o'utput required times */) {
			uint32_t dataSize = parse_xaiger_literal(f);
			f.ignore(dataSize);
			log("ignoring '%c'\n", c);
		}
		else {
			break;
		}
	}

	// The literals in `lut_sources` are from the ABC output design; map them to literals from the ABC input design for name recovery.
	if (got_equivalences) {
		for (auto &[lut, sources] : lut_sources) {
			auto mapped_sources = std::vector<int>{};
			for (auto source : sources) {
				// if `source` is not equivalent to an input design node, skip it.
				if (source >= GetSize(equivalences) || equivalences[source] == ~0u)
					continue;
				mapped_sources.push_back(equivalences[source]);
			}
			lut->set_intvec_attribute(ID::abc9_src, mapped_sources);
		}
	}

	post_process();
}

void AigerReader::parse_aiger_ascii()
{
	std::string line;
	std::stringstream ss;

	unsigned l1, l2, l3;

	// Parse inputs
	for (unsigned i = 1; i <= I; ++i, ++line_count) {
		if (!(f >> l1))
			log_error("Line %u cannot be interpreted as an input!\n", line_count);
		log_debug2("%d is an input\n", l1);
		log_assert(!(l1 & 1)); // Inputs can't be inverted
		RTLIL::Wire *wire = module->addWire(stringf("$aiger$i%d", l1 >> 1));
		wire->port_input = true;
		module->connect(createWireIfNotExists(module, l1), wire);
		inputs.push_back(wire);
	}

	// Parse latches
	RTLIL::Wire *clk_wire = nullptr;
	if (L > 0 && !clk_name.empty()) {
		clk_wire = module->wire(clk_name);
		log_assert(!clk_wire);
		log_debug2("Creating %s\n", clk_name);
		clk_wire = module->addWire(clk_name);
		clk_wire->port_input = true;
		clk_wire->port_output = false;
	}

	for (unsigned i = 0; i < L; ++i, ++line_count) {
		if (!(f >> l1 >> l2))
			log_error("Line %u cannot be interpreted as a latch!\n", line_count);
		log_debug2("%d %d is a latch\n", l1, l2);
		log_assert(!(l1 & 1));
		RTLIL::Wire *q_wire = module->addWire(stringf("$aiger$l%d", l1 >> 1));
		module->connect(createWireIfNotExists(module, l1), q_wire);
		RTLIL::Wire *d_wire = createWireIfNotExists(module, l2);

		if (clk_wire)
			module->addDffGate(NEW_ID, clk_wire, d_wire, q_wire);
		else
			module->addFfGate(NEW_ID, d_wire, q_wire);

		// Reset logic is optional in AIGER 1.9
		if (f.peek() == ' ') {
			if (!(f >> l3))
				log_error("Line %u cannot be interpreted as a latch!\n", line_count);

			if (l3 == 0)
				q_wire->attributes[ID::init] = State::S0;
			else if (l3 == 1)
				q_wire->attributes[ID::init] = State::S1;
			else if (l3 == l1) {
				//q_wire->attributes[ID::init] = RTLIL::Sx;
			}
			else
				log_error("Line %u has invalid reset literal for latch!\n", line_count);
		}
		else {
			// AIGER latches are assumed to be initialized to zero
			q_wire->attributes[ID::init] = State::S0;
		}
		latches.push_back(q_wire);
	}

	// Parse outputs
	for (unsigned i = 0; i < O; ++i, ++line_count) {
		if (!(f >> l1))
			log_error("Line %u cannot be interpreted as an output!\n", line_count);
		std::getline(f, line); // Ignore up to start of next line

		log_debug2("%d is an output\n", l1);
		RTLIL::Wire *wire = module->addWire(stringf("$aiger$o%d", i));
		wire->port_output = true;
		module->connect(wire, createWireIfNotExists(module, l1));
		outputs.push_back(wire);
	}

	// Parse bad properties
	for (unsigned i = 0; i < B; ++i, ++line_count) {
		if (!(f >> l1))
			log_error("Line %u cannot be interpreted as a bad state property!\n", line_count);
		std::getline(f, line); // Ignore up to start of next line

		log_debug2("%d is a bad state property\n", l1);
		RTLIL::Wire *wire = createWireIfNotExists(module, l1);
		wire->port_output = true;
		bad_properties.push_back(wire);
	}

	// TODO: Parse invariant constraints
	for (unsigned i = 0; i < C; ++i, ++line_count)
		std::getline(f, line); // Ignore up to start of next line

	// TODO: Parse justice properties
	for (unsigned i = 0; i < J; ++i, ++line_count)
		std::getline(f, line); // Ignore up to start of next line

	// TODO: Parse fairness constraints
	for (unsigned i = 0; i < F; ++i, ++line_count)
		std::getline(f, line); // Ignore up to start of next line

	// Parse AND
	for (unsigned i = 0; i < A; ++i) {
		if (!(f >> l1 >> l2 >> l3))
			log_error("Line %u cannot be interpreted as an AND!\n", line_count);
		std::getline(f, line); // Ignore up to start of next line

		log_debug2("%d %d %d is an AND\n", l1, l2, l3);
		log_assert(!(l1 & 1));
		RTLIL::Wire *o_wire = createWireIfNotExists(module, l1);
		RTLIL::Wire *i1_wire = createWireIfNotExists(module, l2);
		RTLIL::Wire *i2_wire = createWireIfNotExists(module, l3);
		module->addAndGate("$and" + o_wire->name.str(), i1_wire, i2_wire, o_wire);
	}
}

static unsigned parse_next_delta_literal(std::istream &f, unsigned ref)
{
	unsigned x = 0, i = 0;
	unsigned char ch;
	while ((ch = f.get()) & 0x80)
		x |= (ch & 0x7f) << (7 * i++);
	return ref - (x | (ch << (7 * i)));
}

void AigerReader::parse_aiger_binary()
{
	unsigned l1, l2, l3;
	std::string line;

	if (M != I + L + A)
		log_error("Binary AIGER input is malformed: maximum variable index M is %u, but number of inputs, latches and AND gates adds up to %u.\n", M, I + L + A);

	// Parse inputs
	for (unsigned i = 1; i <= I; ++i) {
		log_debug2("%d is an input\n", i);
		RTLIL::Wire *wire = module->addWire(stringf("$aiger$i%d", i));
		wire->port_input = true;
		module->connect(createWireIfNotExists(module, i << 1), wire);
		inputs.push_back(wire);
	}

	// Parse latches
	RTLIL::Wire *clk_wire = nullptr;
	if (L > 0 && !clk_name.empty()) {
		clk_wire = module->wire(clk_name);
		log_assert(!clk_wire);
		log_debug2("Creating %s\n", clk_name);
		clk_wire = module->addWire(clk_name);
		clk_wire->port_input = true;
		clk_wire->port_output = false;
	}

	l1 = (I+1) * 2;
	for (unsigned i = 0; i < L; ++i, ++line_count, l1 += 2) {
		if (!(f >> l2))
			log_error("Line %u cannot be interpreted as a latch!\n", line_count);
		log_debug("%d %d is a latch\n", l1, l2);
		RTLIL::Wire *q_wire = module->addWire(stringf("$aiger$l%d", l1 >> 1));
		module->connect(createWireIfNotExists(module, l1), q_wire);
		RTLIL::Wire *d_wire = createWireIfNotExists(module, l2);

		if (clk_wire)
			module->addDff(NEW_ID, clk_wire, d_wire, q_wire);
		else
			module->addFf(NEW_ID, d_wire, q_wire);

		// Reset logic is optional in AIGER 1.9
		if (f.peek() == ' ') {
			if (!(f >> l3))
				log_error("Line %u cannot be interpreted as a latch!\n", line_count);

			if (l3 == 0)
				q_wire->attributes[ID::init] = State::S0;
			else if (l3 == 1)
				q_wire->attributes[ID::init] = State::S1;
			else if (l3 == l1) {
				//q_wire->attributes[ID::init] = RTLIL::Sx;
			}
			else
				log_error("Line %u has invalid reset literal for latch!\n", line_count);
		}
		else {
			// AIGER latches are assumed to be initialized to zero
			q_wire->attributes[ID::init] = State::S0;
		}
		latches.push_back(q_wire);
	}

	// Parse outputs
	for (unsigned i = 0; i < O; ++i, ++line_count) {
		if (!(f >> l1))
			log_error("Line %u cannot be interpreted as an output!\n", line_count);
		std::getline(f, line); // Ignore up to start of next line

		log_debug2("%d is an output\n", l1);
		RTLIL::Wire *wire = module->addWire(stringf("$aiger$o%d", i));
		wire->port_output = true;
		module->connect(wire, createWireIfNotExists(module, l1));
		outputs.push_back(wire);
	}

	// Parse bad properties
	for (unsigned i = 0; i < B; ++i, ++line_count) {
		if (!(f >> l1))
			log_error("Line %u cannot be interpreted as a bad state property!\n", line_count);
		std::getline(f, line); // Ignore up to start of next line

		log_debug2("%d is a bad state property\n", l1);
		RTLIL::Wire *wire = createWireIfNotExists(module, l1);
		wire->port_output = true;
		bad_properties.push_back(wire);
	}

	// TODO: Parse invariant constraints
	for (unsigned i = 0; i < C; ++i, ++line_count)
		std::getline(f, line); // Ignore up to start of next line

	// TODO: Parse justice properties
	for (unsigned i = 0; i < J; ++i, ++line_count)
		std::getline(f, line); // Ignore up to start of next line

	// TODO: Parse fairness constraints
	for (unsigned i = 0; i < F; ++i, ++line_count)
		std::getline(f, line); // Ignore up to start of next line

	// Parse AND
	l1 = (I+L+1) << 1;
	for (unsigned i = 0; i < A; ++i, ++line_count, l1 += 2) {
		l2 = parse_next_delta_literal(f, l1);
		l3 = parse_next_delta_literal(f, l2);

		log("%d %d %d is an AND\n", l1, l2, l3);
		log_assert(!(l1 & 1));
		RTLIL::Wire *o_wire = createWireIfNotExists(module, l1);
		RTLIL::Wire *i1_wire = createWireIfNotExists(module, l2);
		RTLIL::Wire *i2_wire = createWireIfNotExists(module, l3);
		module->addAndGate("$and" + o_wire->name.str(), i1_wire, i2_wire, o_wire);
	}
}

void AigerReader::post_process()
{
	unsigned ci_count = 0, co_count = 0;
	for (auto cell : boxes) {
		for (auto &bit : cell->connections_.at(ID(i))) {
			log_assert(bit == State::S0);
			log_assert(co_count < outputs.size());
			bit = outputs[co_count++];
			log_assert(bit.wire && GetSize(bit.wire) == 1);
			log_assert(bit.wire->port_output);
			bit.wire->port_output = false;
		}
		for (auto &bit : cell->connections_.at(ID(o))) {
			log_assert(bit == State::S0);
			log_assert((piNum + ci_count) < inputs.size());
			bit = inputs[piNum + ci_count++];
			log_assert(bit.wire && GetSize(bit.wire) == 1);
			log_assert(bit.wire->port_input);
			bit.wire->port_input = false;
		}
	}

	for (uint32_t i = 0; i < flopNum; i++) {
		RTLIL::Wire *d = outputs[outputs.size() - flopNum + i];
		log_assert(d);
		log_assert(d->port_output);
		d->port_output = false;

		RTLIL::Wire *q = inputs[piNum - flopNum + i];
		log_assert(q);
		log_assert(q->port_input);
		q->port_input = false;

		Cell* ff = module->addFfGate(NEW_ID, d, q);
		ff->attributes[ID::abc9_mergeability] = mergeability[i];
		q->attributes[ID::init] = initial_state[i];
	}

	module->fixup_ports();

	design->scratchpad_set_int("read_aiger.co_count", co_count);

	design->add(module);
	Pass::call_on_module(design, module, "clean");

	for (auto cell : module->cells().to_vector()) {
		if (cell->type != ID($lut)) continue;
		auto y_port = cell->getPort(ID::Y).as_bit();
		if (y_port.wire->width == 1)
			module->rename(cell, stringf("$lut%s", y_port.wire->name));
		else
			module->rename(cell, stringf("$lut%s[%d]", y_port.wire->name, y_port.offset));
	}
}

struct AigerFrontend : public Frontend {
	AigerFrontend() : Frontend("aiger", "read AIGER file") { }
	void help() override
	{
		//   |---v---|---v---|---v---|---v---|---v---|---v---|---v---|---v---|---v---|---v---|
		log("\n");
		log("    read_aiger [options] [filename]\n");
		log("\n");
		log("Load module from an AIGER file into the current design.\n");
		log("\n");
		log("    -module_name <module_name>\n");
		log("        name of module to be created (default: <filename>)\n");
		log("\n");
		log("    -clk_name <wire_name>\n");
		log("        if specified, AIGER latches to be transformed into $_DFF_P_ cells\n");
		log("        clocked by wire of this name. otherwise, $_FF_ cells will be used\n");
		log("\n");
		log("    -map <filename>\n");
		log("        read file with port and latch symbols\n");
		log("\n");
		log("    -xaiger\n");
		log("        read XAIGER extensions\n");
		log("\n");
	}
	void execute(std::istream *&f, std::string filename, std::vector<std::string> args, RTLIL::Design *design) override
	{
		log_header(design, "Executing AIGER frontend.\n");

		RTLIL::IdString clk_name;
		RTLIL::IdString module_name;
		std::string map_filename;
		bool xaiger = false;

		size_t argidx;
		for (argidx = 1; argidx < args.size(); argidx++) {
			std::string arg = args[argidx];
			if (arg == "-module_name" && argidx+1 < args.size()) {
				module_name = design->twines().add(RTLIL::escape_id(args[++argidx]));
				continue;
			}
			if (arg == "-clk_name" && argidx+1 < args.size()) {
				clk_name = design->twines().add(RTLIL::escape_id(args[++argidx]));
				continue;
			}
			if (map_filename.empty() && arg == "-map" && argidx+1 < args.size()) {
				map_filename = args[++argidx];
				continue;
			}
			if (arg == "-xaiger") {
				xaiger = true;
				continue;
			}
			break;
		}
		extra_args(f, filename, args, argidx, true);

		if (module_name.empty()) {
#ifdef _WIN32
			char fname[_MAX_FNAME];
			_splitpath(filename.c_str(), NULL /* drive */, NULL /* dir */, fname, NULL /* ext */);
			char* bn = strdup(fname);
			module_name = design->twines().add(RTLIL::escape_id(bn));
			free(bn);
#else
			char* bn = strdup(filename.c_str());
			module_name = design->twines().add(RTLIL::escape_id(bn));
			free(bn);
#endif
		}

		AigerReader reader(design, *f, module_name, clk_name, map_filename);
		if (xaiger)
			reader.parse_xaiger();
		else
			reader.parse_aiger();
	}
} AigerFrontend;

YOSYS_NAMESPACE_END
