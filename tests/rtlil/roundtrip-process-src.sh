set -euo pipefail

mkdir -p temp

${YOSYS} -p "read_verilog -sv everything.v; write_rtlil temp/roundtrip-process-src.il"
${YOSYS} -p "read_rtlil temp/roundtrip-process-src.il; write_rtlil temp/roundtrip-process-src-reload.il"
grep -q 'attribute \$signal_src' temp/roundtrip-process-src.il
grep -q 'attribute \$compare_src' temp/roundtrip-process-src.il
diff <(tail -n +2 temp/roundtrip-process-src.il) <(tail -n +2 temp/roundtrip-process-src-reload.il)
