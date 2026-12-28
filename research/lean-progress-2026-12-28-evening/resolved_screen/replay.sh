#!/bin/sh
set -eu
cd "$(dirname "$0")"
g++ -O2 -std=c++17 resolved_screen.cpp -o resolved_screen
python3 resolved_screen.py
