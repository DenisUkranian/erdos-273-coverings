#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LC_ALL=C OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS="${OMP_NUM_THREADS:-4}"
unset MAKE_PLANS MAKE_OUTER PYTHONOPTIMIZE
w=$(mktemp -d)
trap 'rm -rf "$w"' EXIT
if [[ -f SHA256SUMS ]]; then sha256sum -c --quiet SHA256SUMS; fi
case "${1:-}" in
  --full) full=1 ;;
  '') full=0 ;;
  *) exit 2 ;;
esac
if [[ "$full" = 1 ]]; then
 g++ -O3 -std=c++17 -fopenmp triple.cpp -o "$w/triple"
 "$w/triple" | sort > "$w/triple.log"
 cmp "$w/triple.log" triple.log
 g++ -O3 -std=c++17 count.cpp -o "$w/count"
 "$w/count" > "$w/c"
 cmp "$w/c" PrimeCounts.tsv
 g++ -O3 -std=c++17 SmoothSieveMoment.cpp -o "$w/smooth"
 "$w/smooth" > "$w/sm"
 cmp "$w/sm" SmoothSieveMoment.tsv
 python3 order/export.py package
 for t in q73 discount rare choose tops
 do
   g++ -std=c++17 -O3 -fopenmp -Ipackage "joint/$t.cpp" -o "$w/$t"
   "$w/$t" <joint/wmin.txt >"$w/$t.actual"
   cmp "$w/$t.actual" "joint/$t.log"
 done
 echo "Rebuilt triples, prime counts and order table"
fi
(
 cd package
 g++ -O3 -std=c++17 -fopenmp load.cpp -o "$w/load"
 "$w/load" > "$w/low"
 if [[ "$full" = 1 ]]; then
  python3 ../basecheck.py > "$w/base"
  tail -n 1 "$w/base"
  python3 ../joint/upgrade.py . --rebuild > "$w/raw"
  grep -v '^SIDE ' "$w/raw" > "$w/j"
 else
  python3 ../joint/upgrade.py . > "$w/j"
 fi
 cmp "$w/j" ../joint/upgraded.log
 head -n "$(wc -l <../joint/result.log)" "$w/j" >"$w/j0"
 cmp "$w/j0" ../joint/result.log
 echo "Joint bounds checked"
)
check_log(){
 python3 "$1.py" > "$w/out"
 cmp "$w/out" "$2.log"
 echo "$1 checked"
}
check_log low low
check_log rank rank
check_log window window
check_log sizes sizes
check_log four four
check_log tree tree
check_log star4 star4
check_log verify report
check_log shearer shearer
check_log finite_core finite_core
check_log band band
check_log cycles cycles
check_log star star
check_log order/check order/check
echo PASS
