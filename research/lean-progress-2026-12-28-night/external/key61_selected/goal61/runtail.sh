#!/bin/bash
set -eu
base=$(realpath "${1:-../../goal61}")
here=$(pwd)
g++ -std=c++17 -O3 -fopenmp -I"$base" tail.cpp -o tail
export OMP_NUM_THREADS=${OMP_NUM_THREADS:-6}
(cd "$base" && "$here/tail" "$here")
while read -r first last low high bound; do
 (cd "$base" && "$here/tail" "$here" "$first" "$last" "$low" "$high" "$bound")
done <rectangles.txt
python3 -B join.py
