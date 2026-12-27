#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
cp ./*.cpp ./*.py PrimeCounts.tsv FinalCertificate.*.log generated.sha256 "$tmp/"
cd "$tmp"
flags=(-std=c++17 -O3 -fsanitize=undefined -fno-sanitize-recover=all)
g++ "${flags[@]}" PrimeCount.cpp -o pi
./pi 33 16 > pi.tsv
cmp PrimeCounts.tsv pi.tsv
g++ "${flags[@]}" PrimeCountIndependent.cpp -o pi2
./pi2 33 < PrimeCounts.tsv
g++ "${flags[@]}" SmoothSieveMoment.cpp -o sm
./sm > SmoothSieveMoment.tsv
sha256sum -c generated.sha256
g++ "${flags[@]}" SmoothSieveIndependent.cpp -o sm2
./sm2 > sm2.tsv
cmp SmoothSieveMoment.tsv sm2.tsv
python3 FinalCertificate.py decimal > decimal.log
python3 FinalCertificate.py binary > binary.log
cmp decimal.log FinalCertificate.decimal.log
cmp binary.log FinalCertificate.binary.log
echo PASS
