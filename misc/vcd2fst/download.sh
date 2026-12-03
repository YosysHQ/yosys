#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")"
COMMIT=e40ba7937336824f12f7db870ea36f6f090dd90d
BASE=https://raw.githubusercontent.com/gtkwave/gtkwave/$COMMIT

curl -fsSL --create-dirs "$BASE/src/helpers/vcd2fst.c"   -o src/helpers/vcd2fst.c
curl -fsSL --create-dirs "$BASE/contrib/rtlbrowse/jrb.c" -o contrib/rtlbrowse/jrb.c
curl -fsSL --create-dirs "$BASE/contrib/rtlbrowse/jrb.h" -o contrib/rtlbrowse/jrb.h
curl -fsSL --create-dirs "$BASE/wave_locale.h"           -o wave_locale.h
