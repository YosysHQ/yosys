#include "kernel/yosys.h"
#include "kernel/log_help.h"

USING_YOSYS_NAMESPACE
PRIVATE_NAMESPACE_BEGIN

struct PropertyIrPass : public Pass {
	PropertyIrPass() : Pass("property_ir", "run Property IR conversions/processing") {}

	bool formatted_help() override {
		auto *help = PrettyHelp::get_current();
		auto content_root = help->get_root();

		content_root->usage("property_ir [options] [selection]");
		content_root->paragraph(
			"something something Python, something something options"
		);

		return true;
	}

	void execute(std::vector<std::string> args, RTLIL::Design *design) override
	{
		// header
		log_header(design, "Executing PROPERTY_IR pass.\n");
		log_experimental("property_ir");

		// handle options
		bool cleanup = true;
		size_t argidx;
		for (argidx = 1; argidx < args.size(); argidx++)
		{
			if (args[argidx] == "-nocleanup") {
				cleanup = false;
				continue;
			}
			break;
		}
		extra_args(args, argidx, design);

		// make a temp directory
		string tempdir_name;
		if (cleanup)
			tempdir_name = get_base_tmpdir() + "/";
		else
			tempdir_name = "_tmp_";
		tempdir_name += proc_program_prefix() + "yosys-pir-XXXXXX";
		tempdir_name = make_temp_dir(tempdir_name);

		// iterate over $property cells
		for (auto *mod : design->all_selected_modules())
		for (auto *cell : mod->selected_cells())
		// what is the difference between ID::X and ID(X)
		if (cell->type == ID::$property)
		{
			// write out document
			log("Found $property cell %s!\n", cell->name);
			auto document = cell->getParam(ID::DATA);
			log_lines(document.decode_string());
		}

		// call python on property documents
		// iterate over modified documents
			// replace document

		// tidy up temp directory
		if (cleanup) {
			log("Removing temp directory.\n");
			remove_directory(tempdir_name);
		}
	}
} PropertyIrPass;

// another pass(?) that generates checker circuits from $property cells documents

// another pass that performs optimizations or otherwise modifies existing documents

PRIVATE_NAMESPACE_END
