#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
root=$PWD
echo '59f959d20896e6207bab05f00d19e637ad3ad3459b1544799574f7198e10aeb8  inputs.tar.xz' | sha256sum --quiet -c -
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
tar -xJf inputs.tar.xz -C "$work"
python3 - "$work/K/inst" <<'PY'
import sys
from pathlib import Path
rows=Path(sys.argv[1]).read_text().splitlines()
expected="1212212121 0 1 0 3 1 0 5 6 13 2".split()
if len(rows)!=13700 or rows[4499].split()[1:]!=expected:
    raise SystemExit("Incorrect initial mask")
record=[line.split() for line in Path("../ledger.tsv").read_text().splitlines() if line.startswith("4499\t")]
if record!=[["4499","121221",*expected,"excluded","private/whole","160762","589220"]]:
    raise SystemExit("Ledger mismatch")
PY
flags=(-O3 -std=c++17 -march=native -DGM=2520 -DCROSSCHECK)
if [[ ${SAN:-0} == 1 ]];then flags+=(-fsanitize=undefined -fno-sanitize-recover=all);fi
g++ "${flags[@]}" table.cpp -o "$work/build"
"$work/build" > "$work/table"
echo "3f6da9c1e60a0d6e1946d65fc8bcd0ae048f9496d22d46f8bd3e210e536a3abf  $work/table" | sha256sum --quiet -c -
g++ "${flags[@]}" private.cpp -o "$work/replay"
export PAIR_TABLE="$work/table" FLOW_CERT="$work/phase/wide.cert" FLOW_SECOND="$work/phase/extra.cert"
cd "$work/new"
echo '4499 0' | "$work/replay" 600000 26 160762 "$root/w" | cmp - "$root/whole"
echo 'Row 4499 matched'
