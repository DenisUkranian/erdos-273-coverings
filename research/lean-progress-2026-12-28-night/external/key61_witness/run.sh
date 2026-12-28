#!/usr/bin/env bash
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1
work=$(mktemp -d);trap 'rm -rf "$work"' EXIT
cd "$(dirname "$0")"
python3 bounds.py
python3 verify.py
python3 densecheck.py
for tool in dense pad;do
 g++ -std=c++17 -O3 -D_GLIBCXX_ASSERTIONS "$tool.cpp" -o "$work/$tool"
 "$work/$tool" > "$work/$tool.log"
 if [[ "$tool" == dense ]];then grep -x 'Lower density numerator 9248432398' "$work/$tool.log";else cat "$work/$tool.log";fi
done
