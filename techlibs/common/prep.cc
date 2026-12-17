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

#include "kernel/register.h"
#include "kernel/celltypes.h"
#include "kernel/rtlil.h"
#include "kernel/log.h"

USING_YOSYS_NAMESPACE
PRIVATE_NAMESPACE_BEGIN

struct PrepPass : public ScriptPass
{
	PrepPass() : ScriptPass("prep", "generic synthesis script") { }

	void help() override
	{
		//   |---v---|---v---|---v---|---v---|---v---|---v---|---v---|---v---|---v---|---v---|
		log("\n");
		log("    prep [options]\n");
		log("\n");
		log("This command runs a conservative RTL synthesis. A typical application for this\n");
		log("is the preparation stage of a verification flow. This command does not operate\n");
		log("on partly selected designs.\n");
		log("\n");
		log("    -top <module>\n");
		log("        use the specified module as top module (default='top')\n");
		log("\n");
		log("    -auto-top\n");
		log("        automatically determine the top of the design hierarchy\n");
		log("\n");
		log("    -flatten\n");
		log("        flatten the design before synthesis. this will pass '-auto-top' to\n");
		log("        'hierarchy' if no top module is specified.\n");
		log("\n");
		log("    -ifx\n");
		log("        passed to 'proc'. uses verilog simulation behavior for verilog if/case\n");
		log("        undef handling. this also prevents 'wreduce' from being run.\n");
		log("\n");
		log("    -memx\n");
		log("        simulate verilog simulation behavior for out-of-bounds memory accesses\n");
		log("        using the 'memory_memx' pass.\n");
		log("\n");
		log("    -nomem\n");
		log("        do not run any of the memory_* passes\n");
		log("\n");
		log("    -rdff\n");
		log("        call 'memory_dff'. This enables merging of FFs into\n");
		log("        memory read ports.\n");
		log("\n");
		log("    -nokeepdc\n");
		log("        do not call opt_* with -keepdc\n");
		log("\n");
		log("    -barriers\n");
		log("        add optimization barriers to all public wires to preserve their structure\n");
		log("        (experimental).\n");
		log("        this limits the optimizations that can be applied to the design to only\n");
		log("        those involving private wires.\n");
		log("\n");
		log("    -formal [multiclock] [memmap]\n");
		log("        preserve formal semantics before performing other optimizations;\n");
		log("        replaces undefined bits and undriven signals with anyseq sources\n");
		log("        for formal verification. run 'async2sync' by default, or\n");
		log("        'clk2fflogic' when multiclock is specified.\n");
		log("        memmap runs 'memory_map -formal', memories are not mapped by default.\n");
		log("\n");
		log("    -run <from_label>[:<to_label>]\n");
		log("        only run the commands between the labels (see below). an empty\n");
		log("        from label is synonymous to 'begin', and empty to label is\n");
		log("        synonymous to the end of the command list.\n");
		log("\n");
		log("\n");
		log("The following commands are executed by this synthesis command:\n");
		help_script();
		log("\n");
	}

	string top_module, fsm_opts;
	bool autotop, flatten, ifxmode, memxmode, nomemmode, nokeepdc, rdff, barriers, formal, multiclock, memmap;

	void clear_flags() override
	{
		top_module.clear();

		autotop = false;
		flatten = false;
		ifxmode = false;
		memxmode = false;
		nomemmode = false;
		nokeepdc = false;
		rdff = false;
		barriers = false;
		formal = false;
		multiclock = false;
		memmap = false;
	}

	void execute(std::vector<std::string> args, RTLIL::Design *design) override
	{
		string run_from, run_to;

		size_t argidx;
		for (argidx = 1; argidx < args.size(); argidx++)
		{
			if (args[argidx] == "-top" && argidx+1 < args.size()) {
				top_module = args[++argidx];
				continue;
			}
			if (args[argidx] == "-run" && argidx+1 < args.size()) {
				size_t pos = args[argidx+1].find(':');
				if (pos == std::string::npos) {
					run_from = args[++argidx];
					run_to = args[argidx];
				} else {
					run_from = args[++argidx].substr(0, pos);
					run_to = args[argidx].substr(pos+1);
				}
				continue;
			}
			if (args[argidx] == "-auto-top") {
				autotop = true;
				continue;
			}
			if (args[argidx] == "-flatten") {
				flatten = true;
				continue;
			}
			if (args[argidx] == "-ifx") {
				ifxmode = true;
				continue;
			}
			if (args[argidx] == "-memx") {
				memxmode = true;
				continue;
			}
			if (args[argidx] == "-nomem") {
				nomemmode = true;
				continue;
			}
			if (args[argidx] == "-nordff") {
				rdff = false;
				continue;
			}
			if (args[argidx] == "-rdff") {
				rdff = true;
				continue;
			}
			if (args[argidx] == "-nokeepdc") {
				nokeepdc = true;
				continue;
			}
			if (args[argidx] == "-barriers") {
				barriers = true;
				continue;
			}
			if (args[argidx] == "-formal") {
				formal = true;
				multiclock = false;
				memmap = false;
				while (argidx+1 < args.size()) {
					if (args[argidx+1] == "multiclock")
						multiclock = true;
					else if (args[argidx+1] == "memmap")
						memmap = true;
					else
						break;
					argidx++;
				}
				continue;
			}
			break;
		}
		extra_args(args, argidx, design);

		if (!design->full_selection())
			log_cmd_error("This command only operates on fully selected designs!\n");

		log_header(design, "Executing PREP pass.\n");
		log_push();

		run_script(design, run_from, run_to);

		log_pop();
	}

	void script() override
	{

		if (check_label("begin"))
		{
			if (help_mode) {
				run("hierarchy -check [-top <top> | -auto-top]");
			} else {
				if (top_module.empty()) {
					if (flatten || autotop)
						run("hierarchy -check -auto-top");
					else
						run("hierarchy -check");
				} else
					run(stringf("hierarchy -check -top %s", top_module));
			}

			if (help_mode || barriers)
				run("optbarriers", "(if -barriers)");
			if (help_mode)
				run("proc [-ifx]");
			else
				run(ifxmode ? "proc -ifx -noopt" : "proc");
		}

		if (check_label("formal", "(if -formal)") && (formal || help_mode))
		{
			// I think this can be folded into one command if attributes are selected internally
			run("setundef -undriven -anyseq   a:anyseq  ");
			run("setundef -undriven -anyconst a:anyconst");
			run("setundef -undriven -allseq   a:allseq  ");
			run("setundef -undriven -allconst a:allconst");

			run("peepopt -formalclk");
			run("check"); // emit a warning for remaining undriven cellls
			run("techmap -D KEEPDC       -max_iter 1 t:$shiftx"); // (issue 6650)
			run("techmap -map +/pmux_x.v -max_iter 1 t:$pmux");
			run("setundef -undriven -anyseq");
			// TODO: warn on any x-output cells
			// TODO: error on undriven or x bits
			run("check -assert");
			run("memory_nordff");

			if (help_mode) {
				run("async2sync", "(if -formal without multiclock)");
				run("clk2fflogic -nopeepopt -nolower", "(if -formal multiclock)");
			} else
				run(multiclock ? "clk2fflogic" : "async2sync");

			run("chformal -lower");
			if (help_mode || memmap)
				run("memory_map -formal", "(if -formal memmap)");
			run("formalff -setundef -ff2anyinit -hierarchy");

		}

		if (check_label("coarse"))
		{
			if (help_mode || flatten) {
				run("check");
				if (help_mode)
					run("flatten [-barriers]", "(if -flatten)");
				else
					run(barriers ? "flatten -barriers" : "flatten");
			}
			run("future");
			run(nokeepdc ? "opt_expr" : "opt_expr -keepdc");
			run("check");
			run("opt_clean");
			run(nokeepdc ? "opt -noff" : "opt -noff -keepdc");
			if (!ifxmode) {
				if (help_mode)
					run("wreduce -keepdc [-memx]");
				else if (nokeepdc)
					run(memxmode ? "wreduce -memx" : "wreduce");
				else
					run(memxmode ? "wreduce -keepdc -memx" : "wreduce -keepdc");
			}
			if (!nomemmode) {
				if (help_mode || rdff)
					run("memory_dff", "(if -rdff)");
				if (help_mode || memxmode)
					run("memory_memx", "(if -memx)");
				run("opt_clean");
				run("memory_collect");
			}
			run(nokeepdc ? "opt -noff -fast" : "opt -noff -keepdc -fast");
			run("sort");
		}

		if (check_label("check"))
		{
			run("stat");
			run("check");
		}
	}
} PrepPass;

PRIVATE_NAMESPACE_END
