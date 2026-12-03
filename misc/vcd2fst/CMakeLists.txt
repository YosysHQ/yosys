cmake_minimum_required(VERSION 3.28)
project(vcd2fst LANGUAGES CXX C)

# vcd2fst sources are fetched from gtkwave by download.sh
set(FST_DIR ${CMAKE_CURRENT_SOURCE_DIR}/../../libs/fst)

add_executable(vcd2fst
    src/helpers/vcd2fst.c
    contrib/rtlbrowse/jrb.c
    contrib/rtlbrowse/jrb.h
    wave_locale.h
    ${FST_DIR}/config.h
    ${FST_DIR}/fastlz.cc
    ${FST_DIR}/fastlz.h
    ${FST_DIR}/fstapi.cc
    ${FST_DIR}/fstapi.h
    ${FST_DIR}/lz4.cc
    ${FST_DIR}/lz4.h
)
target_include_directories(vcd2fst PRIVATE ${CMAKE_CURRENT_SOURCE_DIR} ${FST_DIR})
target_compile_definitions(vcd2fst PRIVATE HAVE_GETOPT_H PACKAGE_BUGREPORT="")
target_link_libraries(vcd2fst z pthread)

install(TARGETS vcd2fst RUNTIME DESTINATION bin)
