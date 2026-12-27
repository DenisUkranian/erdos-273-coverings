#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
cp ./*.cpp ./*.py ./*.log generated.sha256 ../screened-cubic/SmoothSieveMoment.cpp "$tmp/"
cd "$tmp"
flags=(-std=c++17 -O3 -fsanitize=undefined -fno-sanitize-recover=all)
g++ "${flags[@]}" SmoothSieveMoment.cpp -o sm
./sm > SmoothSieveMoment.tsv
sha256sum -c generated.sha256
for src in forest degreelaw fulltail twocore; do
 g++ "${flags[@]}" "$src.cpp" -o "$src"
done
./forest 151 2000000 200 1 | cmp - forest200.log
./degreelaw 151 2000000 185 2 | cmp - d2law_185.log
./degreelaw 151 2000000 175 2 | cmp - d2law_175.log
./fulltail | cmp - fulltail.log
./twocore 127 500000 185 | cmp - twocore185.log
./twocore 127 500000 175 | cmp - twocore175.log
python3 verify.py
