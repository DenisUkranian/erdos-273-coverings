#!/usr/bin/env bash
# The original external archives are needed only for replaying the searches.
set -euo pipefail
unset PYTHONOPTIMIZE
base=$(realpath "$1")
supp=$(realpath "$2")
export PROOF=$(cd "$(dirname "$0")" && pwd)
echo "951c38c2a3429f69c4433b1e85fbb54b8a97983710c8ba8499f74aa16d5c52a3  $base"|sha256sum --quiet -c -
echo "42926bfe65b57cd879017d30d15ea72df0e5a6e5d5196d25745a0ca56368bdfe  $supp"|sha256sum --quiet -c -
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
unzip -q "$supp" -d "$temp"
cd "$temp"
sha256sum --quiet -c SHA256SUMS
python3 - <<'PY'
from pathlib import Path as P
s=P('check.sh').read_text()
assert s.count('bash "$EXTRA/weighted.sh"')==1
P('driver.sh').write_text(s.replace('bash "$EXTRA/weighted.sh"','bash "$EXTRA/run.sh"'))
s=P('weighted.sh').read_text()
k=s.index(' while read -r name lim;do')
P('run.sh').write_text(s[:k]+'''
 python3 "$PROOF/quota13.py" "$p"
 sha256sum --quiet -c "$PROOF/inputs13.tsv"
 g++ -std=c++17 -march=native -O3 -DDIAG -DGM=2520 -IC -Ib -Ib/uni/src -IU/pair -iquote T -iquote "$p/engine" -iquote "$tmp" refined.cpp -o refined
 echo 'Verified solver inputs.'
 cd V/profile
 for solver in swift fusion;do
   base="$p/records/$solver"
   awk '{print $1,$24,$25}' "$base" | "../../$solver" 180000 12 159526 |cmp - "$base"
   echo "$solver verified"
 done
 awk '{print $1,$24,$25}' "$PROOF/trees13.tsv"|../../refined 180000 13 159185|cmp - "$PROOF/trees13.tsv"
 echo 'All additional trees verified.'
 )
fi
''')
PY
PAIR=0 TREES=1 MODEL=0 ANCESTRY=0 WEIGHTED=0 ARC=0 QUOTA=1 bash driver.sh "$base"
