set -euo pipefail

mkdir -p temp

# If a different version of Yosys with different constids.inc wrote a file,
# the integers have to get remapped when read into this version
cat > temp/moved-static.il <<EOF
autoidx 1
metadata
  twines
    root 42 "A"
    suffix 999999 42 ".sub"
  end
end
module \$pub@999999
  wire input 1 \\a
end
EOF

${YOSYS} -p "read_rtlil temp/moved-static.il; write_rtlil temp/moved-static-out.il"
grep -q '# \\A.sub' temp/moved-static-out.il

cat > temp/stale-dynamic.il <<EOF
autoidx 1
metadata
  twines
    root 3 "everything"
    suffix 4 3 ".sub"
    root 5 "tiny"
  end
end
module \$pub@5
  wire input 1 \$pub@4
end
EOF

${YOSYS} -p "read_rtlil temp/stale-dynamic.il; write_rtlil temp/stale-dynamic-out.il"
grep -q '# \\tiny' temp/stale-dynamic-out.il
grep -q '# \\everything.sub' temp/stale-dynamic-out.il

${YOSYS} -p "read_rtlil temp/moved-static.il; write_rtlil temp/roundtrip.il"
grep -q 'root .* "A"' temp/roundtrip.il

cat > temp/split-static.il <<EOF
autoidx 1
metadata
  twines
    root 5000 "\$an"
    suffix 5001 5000 "d"
  end
end
module \\top
  wire input 1 \\a
  wire input 2 \\b
  wire output 3 \\y
  cell \$priv@5001 \\c
    parameter \\A_SIGNED 0
    parameter \\A_WIDTH 1
    parameter \\B_SIGNED 0
    parameter \\B_WIDTH 1
    parameter \\Y_WIDTH 1
    connect \\A \\a
    connect \\B \\b
    connect \\Y \\y
  end
end
EOF

${YOSYS} -p "read_rtlil temp/split-static.il; write_rtlil temp/split-static-out.il"
grep -q 'cell \$and \\c' temp/split-static-out.il
