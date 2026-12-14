# Included by the hypothesis preset (CMAKE_PROJECT_INCLUDE), so Yosys's CMake files stay untouched.
# Adds empty coverage hooks to pyosys. With libFuzzer LD_PRELOADed, its hooks are found first and take over.

set(HYPOTHESIS_SANCOV_STUBS "${CMAKE_CURRENT_LIST_DIR}/sancov_stubs.cc")

function(hypothesis_add_sancov_stubs)
	if (TARGET pyosys)
		target_sources(pyosys PRIVATE "${HYPOTHESIS_SANCOV_STUBS}")
	endif()
endfunction()

# pyosys isn't defined yet when this runs, right after project()
cmake_language(DEFER CALL hypothesis_add_sancov_stubs)
