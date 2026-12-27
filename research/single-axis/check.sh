#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
cp ./*.cpp ./*.py ./*.tsv ./*.log generated.sha256 "$tmp/"
cd "$tmp"
flags=(-O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=all)
g++ "${flags[@]}" -fopenmp axiswheel.cpp -o axiswheel
OMP_NUM_THREADS=6 ./axiswheel > axiswheel.tsv
sha256sum -c generated.sha256
g++ "${flags[@]}" -fopenmp axiswheel2.cpp -o axiswheel2
OMP_NUM_THREADS=6 ./axiswheel2 > axiswheel2.tsv
cmp axiswheel.tsv axiswheel2.tsv
for src in axesum axesum0; do
 g++ "${flags[@]}" "$src.cpp" -o "$src"
 "./$src" > "$src.replay.tsv"
 cmp "$src.replay.tsv" "$src.tsv"
done
g++ "${flags[@]}" prime_moments.cpp -o prime_moments
./prime_moments > prime_moments.replay.log
cmp prime_moments.replay.log prime_moments.log
python3 verify.py | cmp - verify.log
echo PASS
