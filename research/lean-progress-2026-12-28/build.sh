#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
for f in sources-*.zip; do unzip -oq "$f"; done
export LEAN_PATH="src"
while read -r m; do
  echo "Checking $m"
  lean -s 65536 -o "src/$m.olean" "src/$m.lean"
done < build_order.txt
