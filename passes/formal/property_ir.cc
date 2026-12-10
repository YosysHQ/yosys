#include "kernel/yosys.h"
#include "kernel/log_help.h"
#include <filesystem>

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

		content_root->option("-dump <dir>",
			"write property documents to given directory without running anything. "
			"Use '-' to print to stdout instead."
		);
		content_root->option("-nocleanup", "Do not delete temporary files and directories. Useful for debugging.");

		return true;
	}

	void execute(std::vector<std::string> args, RTLIL::Design *design) override
	{
		// header
		log_header(design, "Executing PROPERTY_IR pass.\n");
		log_experimental("property_ir");

		// handle options
		std::string tempdir_name;
		bool dump = false;
		bool cleanup = true;
		size_t argidx;
		for (argidx = 1; argidx < args.size(); argidx++)
		{
			if (args[argidx] == "-dump" && argidx + 1 < args.size()) {
				tempdir_name = args[++argidx];
				dump = true;
				cleanup = false;
				continue;
			}
			if (args[argidx] == "-nocleanup") {
				cleanup = false;
				continue;
			}
			break;
		}
		extra_args(args, argidx, design);

		// make a temp directory
		if (!dump) {
			if (cleanup)
				tempdir_name = get_base_tmpdir() + "/";
			else
				tempdir_name = "_tmp_";
			tempdir_name += proc_program_prefix() + "yosys-pir-XXXXXX";
			tempdir_name = make_temp_dir(tempdir_name);
		} else if (tempdir_name != "-") {
			rewrite_filename(tempdir_name);
			if (!create_directory(tempdir_name))
				log_cmd_error("Unable to create directory '%s'\n", tempdir_name);
		}

		std::filesystem::path tempdir(tempdir_name);

		// iterate over $property cells
		for (auto *mod : design->all_selected_modules())
		for (auto *cell : mod->selected_cells())
		if (cell->type == ID::$property)
		{
			log("Found $property cell %s!\n", cell->name);

			std::ostream *f;
			if (tempdir_name == "-") {
				f = &std::cout;
			} else {
				// construct file path
				// TODO do we need to escape the name at all?
				auto file_name = stringf("%s.pir", cell->name.unescape());
				auto file = tempdir / file_name;

				// open file for write
				std::ofstream *ff = new std::ofstream();
				ff->open(file.c_str(), std::ofstream::trunc);
				if (dump)
					yosys_output_files.insert(file.string());
				if (ff->fail()) {
					delete ff;
					log_error("Can't open output file `%s' for writing: %s\n", file.string(), strerror(errno));
				}
				f = ff;
			}

			// write out document
			auto document = cell->getParam(ID::DATA);
			*f << document.decode_string() << "\n";
			f->flush();
		}

		if (dump)
			return;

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
