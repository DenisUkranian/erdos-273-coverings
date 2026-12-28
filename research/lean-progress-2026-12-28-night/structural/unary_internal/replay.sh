#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
g++ -O3 -std=c++17 unary_source273/mixed_moment.cpp -o /tmp/ep273_mixed_moment
/tmp/ep273_mixed_moment > /tmp/ep273_mixed_moment.log
cmp unary_source273/mixed_moment.log /tmp/ep273_mixed_moment.log
g++ -O3 -std=c++17 unary_source273/hinge.cpp -o /tmp/ep273_unary_hinge
/tmp/ep273_unary_hinge > /tmp/ep273_unary_hinge.log
cmp unary_source273/hinge.log /tmp/ep273_unary_hinge.log
g++ -O3 -std=c++17 -fopenmp unary_source273/triple_hinge.cpp -o /tmp/ep273_triple_hinge
OMP_NUM_THREADS=2 /tmp/ep273_triple_hinge > /tmp/ep273_triple_hinge.log
sort unary_source273/triple_hinge.log >/tmp/ep273_triple_expected_sorted.log
sort /tmp/ep273_triple_hinge.log >/tmp/ep273_triple_actual_sorted.log
cmp /tmp/ep273_triple_expected_sorted.log /tmp/ep273_triple_actual_sorted.log
for x in budget hinge_budget high_block high_support higher_rank_excess hetero_old refine_triples verify_results; do
 python -u unary_source273/"$x".py >/tmp/"$x".log
 cmp unary_source273/"$x".log /tmp/"$x".log
done
sha256sum -c SHA256SUMS
