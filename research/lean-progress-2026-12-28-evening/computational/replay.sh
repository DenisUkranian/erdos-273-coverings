#!/bin/sh
set -eu
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export PYTHONDONTWRITEBYTECODE=1
for p in ranks defect3 report dense; do
  python3 "$p.py" > "$work/$p.log"
  cmp "$work/$p.log" "$p.log"
  echo "$p: exact replay passed"
done
python3 audit.py
