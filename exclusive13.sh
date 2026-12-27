#!/usr/bin/env bash
# The original external archives are needed only for replaying the searches.
set -euo pipefail
unset PYTHONOPTIMIZE
base=$(realpath "$1")
supp=$(realpath "$2")
export PROOF=$(cd "$(dirname "$0")" && pwd)
echo "951c38c2a3429f69c4433b1e85fbb54b8a97983710c8ba8499f74aa16d5c52a3  $base"|sha256sum --quiet -c -
echo "eb70e91d14912fee929a3167932ec3909c203b89b796486b7d684fa428fb4395  $supp"|sha256sum --quiet -c -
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
 sed 's/==244/==94/' "$PROOF/quota13.py" > make94.py
 python3 make94.py "$p"
 python3 "$PROOF/exclusive13.py" "$p"
 sha256sum --quiet -c "$PROOF/checks13.tsv"
 g++ -std=c++17 -march=native -O3 -DDIAG -DGM=2520 -IC -Ib -Ib/uni/src -IU/pair -iquote T -iquote "$p/engine" -iquote "$tmp" refined.cpp -o refined
 echo 'Verified solver inputs.'
 cd V/profile
 awk '{print $1,$24,$25}' "$PROOF/debits13.tsv"|../../refined 200000 13 159045|cmp - "$PROOF/debits13.tsv"
 echo 'All additional trees verified.'
 )
fi
''')
PY
PAIR=0 TREES=1 MODEL=0 ANCESTRY=0 WEIGHTED=0 ARC=0 QUOTA=1 bash driver.sh "$base"
