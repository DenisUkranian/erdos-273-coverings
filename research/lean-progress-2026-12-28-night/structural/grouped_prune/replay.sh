#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
for x in grouped literal future memo; do
  g++ -std=c++17 -O3 -DFAST "Grid26_${x}.cpp" -o "Grid26_${x}"
  printf '4942 100530\n4878 100333\n5032 97269\n10660 98000\n' | "./Grid26_${x}" 10000000 26 0
done
