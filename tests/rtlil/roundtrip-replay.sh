set -euo pipefail

mkdir -p temp

${YOSYS} -p "read_verilog -sv everything.v; proc; opt; write_rtlil temp/replay-saved.il; opt -full; wreduce; alumacc; write_rtlil temp/replay-continued.il"
${YOSYS} -p "read_rtlil temp/replay-saved.il; write_rtlil temp/replay-rewritten.il; opt -full; wreduce; alumacc; write_rtlil temp/replay-reloaded.il"

tail -n +2 temp/replay-saved.il > temp/replay-saved-nogen.il
tail -n +2 temp/replay-rewritten.il > temp/replay-rewritten-nogen.il
diff temp/replay-saved-nogen.il temp/replay-rewritten-nogen.il

tail -n +2 temp/replay-continued.il > temp/replay-continued-nogen.il
tail -n +2 temp/replay-reloaded.il > temp/replay-reloaded-nogen.il
diff temp/replay-continued-nogen.il temp/replay-reloaded-nogen.il
