set -euo pipefail

mkdir -p temp

cat > temp/process-attributes.il <<'EOT'
module \top
  wire width 2 input 1 \sel
  wire width 4 input 2 \a
  wire input 3 \clk
  wire width 4 output 4 \y
  wire width 4 \t
  process \p
    attribute \src "assign.v:1.1-1.2"
    assign \t \y
    attribute \src "switch.v:1.1-1.2"
    attribute $signal_src "signal.v:1.1-1.2"
    switch \sel
      attribute \src "case.v:1.1-1.2"
      attribute $compare_src "compare.v:1.1-1.2"
      case 2'00
        attribute \src "case_assign.v:1.1-1.2"
        assign \t \a
    end
    sync posedge \clk
      attribute \src "update.v:1.1-1.2"
      update \y \t
  end
end
EOT

${YOSYS} -p "read_rtlil temp/process-attributes.il; write_rtlil temp/process-attributes-write.il"
${YOSYS} -p "read_rtlil temp/process-attributes-write.il; write_rtlil temp/process-attributes-reload.il"
for place in assign switch signal case compare case_assign update; do
	grep -q "# $place.v:1.1-1.2" temp/process-attributes-write.il
done
diff <(tail -n +2 temp/process-attributes-write.il) <(tail -n +2 temp/process-attributes-reload.il)
