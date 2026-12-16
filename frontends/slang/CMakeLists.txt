include(lib/cmake/GitRevision.cmake)
git_rev_parse(YOSYS_SLANG_REVISION ${CMAKE_CURRENT_SOURCE_DIR}/lib)
git_rev_parse(SLANG_REVISION ${PROJECT_SOURCE_DIR}/libs/slang)
configure_file(${CMAKE_CURRENT_SOURCE_DIR}/lib/src/version.h.in ${CMAKE_CURRENT_BINARY_DIR}/version.h)

yosys_frontend(slang
	lib/src/yosys_plugin/abort_helpers.cc
    lib/src/yosys_plugin/backend_builder.cc
    lib/src/yosys_plugin/backend_builder.h
    lib/src/yosys_plugin/blackboxes.cc
    lib/src/yosys_plugin/cases.cc
    lib/src/yosys_plugin/cases.h
    lib/src/yosys_plugin/driver.cc
    lib/src/yosys_plugin/ir.cc
    lib/src/yosys_plugin/ir.h
    lib/src/yosys_plugin/sva.cc
    lib/src/addressing.cc
    lib/src/async_pattern.cc
    lib/src/async_pattern.h
    lib/src/builder.cc
    lib/src/calculate.cc
    lib/src/diag.cc
    lib/src/diag.h
    lib/src/initialization.cc
    lib/src/lvalue.cc
    lib/src/memory.h
    lib/src/naming.cc
    lib/src/procedural.cc
    lib/src/slang_frontend.cc
    lib/src/slang_frontend.h
    lib/src/statements.h
    lib/src/variables.cc
    lib/src/variables.h
	${CMAKE_CURRENT_BINARY_DIR}/version.h
	DEFINITIONS
		YOSYS_MAJOR=${YOSYS_VERSION_MAJOR}
		YOSYS_MINOR=${YOSYS_VERSION_MINOR}
		YOSYS_COMMIT=${YOSYS_VERSION_COMMIT}
	ENABLE_IF
		YOSYS_ENABLE_SLANG
	INCLUDE_DIRS
		${CMAKE_CURRENT_SOURCE_DIR}/lib/src
		${CMAKE_CURRENT_SOURCE_DIR}/lib/third_party/hashlib
		${CMAKE_CURRENT_SOURCE_DIR}/lib/src/yosys_plugin
		${CMAKE_CURRENT_BINARY_DIR}
	LIBRARIES
		$<${YOSYS_ENABLE_SLANG}:slang::slang>
)
