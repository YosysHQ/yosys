# Syntax:
#
# 	yosys_cxx_library(<target> {SHARED|STATIC}
# 		OUTPUT_NAME <name>
# 		[INSTALL_IF <condition>]
# 		[EXPORT <export_set>]
# 	)
#
# Creates a library target `<target>` with `SHARED` or `STATIC` scope called `<name>` (or `<target>` if
# not specified), placed in the root of the build directory and prefixed with `${YOSYS_PROGRAM_PREFIX}`.
# Target is built by default and installed only if `<condition>` (an `if()` expression) is true.
# If installed and `EXPORT` is given, target is added to `<export_set>`.
#
function(yosys_cxx_library arg_TARGET arg_SCOPE)
	cmake_parse_arguments(PARSE_ARGV 2 arg "" "OUTPUT_NAME;INSTALL_IF;EXPORT" "")
	if (NOT arg_OUTPUT_NAME)
		message(FATAL_ERROR "OUTPUT_NAME argument is mandatory")
	endif()

	add_library(${arg_TARGET} ${arg_SCOPE})
	set_target_properties(${arg_TARGET} PROPERTIES
		PREFIX "${YOSYS_PROGRAM_PREFIX}"
		OUTPUT_NAME "${arg_OUTPUT_NAME}"
		RUNTIME_OUTPUT_DIRECTORY ${YOSYS_CMAKE_BINARY_DIR}
	)
	if (${arg_INSTALL_IF})
		set(export_args)
		if (arg_EXPORT)
			set(export_args EXPORT ${arg_EXPORT})
		endif()
		install(TARGETS ${arg_TARGET} ${export_args} DESTINATION ${YOSYS_INSTALL_LIBDIR})
	else()
		set_target_properties(${arg_TARGET} PROPERTIES EXCLUDE_FROM_ALL TRUE)
	endif()
endfunction()

# Syntax:
#
# 	yosys_cxx_executable(<target>
# 		[OUTPUT_NAME <name>]
# 		[INSTALL_IF <condition>]
# 	)
#
# Creates an executable target `<target>` scope called `<name>` (or `<target>` if not specified),
# placed in the root of the build directory and prefixed with `${YOSYS_PROGRAM_PREFIX}`.
# Target is built by default and installed only if `<condition>` (an `if()` expression) is true.
#
function(yosys_cxx_executable arg_TARGET)
	cmake_parse_arguments(PARSE_ARGV 1 arg "" "OUTPUT_NAME;INSTALL_IF" "")
	if (NOT arg_OUTPUT_NAME)
		message(FATAL_ERROR "OUTPUT_NAME argument is mandatory")
	endif()

	add_executable(${arg_TARGET})
	set_target_properties(${arg_TARGET} PROPERTIES
		PREFIX "${YOSYS_PROGRAM_PREFIX}"
		OUTPUT_NAME "${arg_OUTPUT_NAME}"
		RUNTIME_OUTPUT_DIRECTORY ${YOSYS_CMAKE_BINARY_DIR}
	)
	if (${arg_INSTALL_IF})
		install(TARGETS ${arg_TARGET} DESTINATION ${YOSYS_INSTALL_BINDIR})
	else()
		set_target_properties(${arg_TARGET} PROPERTIES EXCLUDE_FROM_ALL TRUE)
	endif()
endfunction()

# Syntax:
#
# 	yosys_python_executable(<target> <source>
# 		[INSTALL_IF <condition>]
# 	)
#
# Installs Python script `<source>` as an executable in the standard binary directory, adding
# a launcher wrapper if the platform requires it. Inside `<source>`, several substitutions
# are available:
#  - `@PYTHON_SHEBANG@` will be replaced with an appropriate shebang line (without the initial `#!`)
#  - `@YOSYS_PROGRAM_PREFIX@` will be replaced with the program prefix
#  - any other `@\w+@` tokens have unspecified behavior and must not be used
# Target is always built but installed only if `<condition>` (an `if()` expression) is true.
#
function(yosys_python_executable basename source)
	cmake_parse_arguments(PARSE_ARGV 2 arg "" "INSTALL_IF" "")

	if (CMAKE_SYSTEM_NAME STREQUAL Windows AND DEFINED ENV{MSYSTEM})
		execute_process(
			COMMAND cygpath -w -m ${CMAKE_INSTALL_BINDIR}/python3
			OUTPUT_VARIABLE PYTHON_SHEBANG
			COMMAND_ERROR_IS_FATAL ANY
		)

		add_executable(${basename} ${YOSYS_CMAKE_SOURCE_DIR}/misc/launcher.c)
		target_compile_definitions(${basename} PRIVATE GUI=0)
		set(scriptname ${YOSYS_CMAKE_BINARY_DIR}/${YOSYS_PROGRAM_PREFIX}${basename}-script.py)
		configure_file(${CMAKE_CURRENT_SOURCE_DIR}/${source} ${scriptname} @ONLY)
		if (${arg_INSTALL_IF})
			install(TARGETS ${basename} DESTINATION ${YOSYS_INSTALL_BINDIR})
			install(FILES ${scriptname} DESTINATION ${YOSYS_INSTALL_BINDIR})
		endif()
	else()
		set(PYTHON_SHEBANG "/usr/bin/env python3")
		if (CMAKE_SYSTEM_NAME STREQUAL Windows AND CMAKE_C_COMPILER_ID MATCHES "GNU|Clang")
			set(scriptname ${YOSYS_CMAKE_BINARY_DIR}/${YOSYS_PROGRAM_PREFIX}${basename}.py)
			message(WARNING
				"GCC/Clang detected on Windows but MSYSTEM ENV var was not set. "
				"Skipping yosys Python wrapper executable ${basename}${CMAKE_EXECUTABLE_SUFFIX}. "
				"Shebang for ${scriptname} probably needs adjustments.")
		elseif (MSVC)
			set(scriptname ${YOSYS_CMAKE_BINARY_DIR}/${YOSYS_PROGRAM_PREFIX}${basename}.py)
			message(WARNING "Building yosys Python wrapper executable ${basename}${CMAKE_EXECUTABLE_SUFFIX} "
				"is not yet supported on MSVC. Shebang for ${scriptname} probably needs adjustments.")
		else()	# Probably a *nix system.
			set(scriptname ${YOSYS_CMAKE_BINARY_DIR}/${YOSYS_PROGRAM_PREFIX}${basename})
		endif()

		configure_file(${CMAKE_CURRENT_SOURCE_DIR}/${source} ${scriptname} USE_SOURCE_PERMISSIONS @ONLY)
		if (${arg_INSTALL_IF})
			install(PROGRAMS ${scriptname} DESTINATION ${YOSYS_INSTALL_BINDIR})
		endif()
	endif()
endfunction()
