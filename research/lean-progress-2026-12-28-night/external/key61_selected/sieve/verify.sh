#!/usr/bin/env bash
set -euo pipefail
P=$(cd "$(dirname "$0")" && pwd)
H=$(realpath "$1")
E=$(realpath "$2")
R=$(realpath "${3:-$E/../repair}")
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=2 PYTHONDONTWRITEBYTECODE=1 PYTHONPATH="$H" LC_ALL=C
cd "$T"
for name in grid.bin heights.bin outside.bin up61.json;do ln -s "$H/$name" .;done
for name in restricted.csv big.log;do ln -s "$E/$name" .;done
echo "677bd0676c6c95067488dd2e66a2f01c9f5d702a0af6e5ae5440629588ede517  outside.bin" | sha256sum --quiet --check -
python3 "$P/params.py" mass.bin > charges.log
g++ -I"$H" -O3 -std=c++17 -fopenmp -D_GLIBCXX_ASSERTIONS "$P/supports.cpp" -o supports
./supports mass.bin >> charges.log
cmp charges.log "$P/charges.log"
python3 "$P/improved.py" "$H" "$E" "$R" > improved.log
cmp improved.log "$P/improved.log"
cat improved.log
