#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
A=$PWD
export PYTHONPATH="$A/../goal61:$A/../extra61" OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
w=$(mktemp -d)
trap 'rm -rf "$w"' EXIT
cd "$w"
for h in grid heights outside; do ln -s "$A/../goal61/$h.bin" .;done
cp "$A/../repair/improved.csv" "$A/../extra61/big.log" .
for n in pins displays meet intersection; do
 python3 "$A/$n.py" > "$n.log";cmp "$n.log" "$A/$n.log"
done
g++ -std=c++17 -O3 "$A/counts.cpp" -o counts
awk '{print $8}' displays.log | ./counts >counts.log
cmp "$A/counts.log" counts.log
awk '/^required17/{print $2}' intersection.log | ./counts >subset.log
cmp "$A/subset.log" subset.log
echo 'OK analytic'
