# Exact source replay

Place the original Fast_UA packet at `fast_latest/` and the Key63_Ranks
packet at `external_key63_ranks/`, next to this `rank/` folder. These are
prior numerical proof dependencies, not included in this compact source
increment. Use the exact input files pinned in `DEPENDENCY_SHA256SUMS`.
The original root `grid.bin` and exact fixed-cap source arrays are needed
for regenerating the inherited pure matrix; follow their supplied replay
instructions. No optimization or phase assignment search is required here.
Keep assertions enabled; use one worker where appropriate. Commands below
assume `rank/` is this directory, and `work/` is a scratch output directory.

1. Generate the earlier row-preserving pure matrix with original source:

```sh
mkdir -p work
(cd fast_latest; OPENBLAS_NUM_THREADS=1 python ../rank/source/pure_matrix_fast.py ../work/pure_matrix_fast.json.gz)
(cd external_key63_ranks/package; OPENBLAS_NUM_THREADS=1 python ../../rank/source/pure_matrix_rank_joint_recompute.py ../../work/pure_matrix_fast.json.gz ../../work/pure_matrix_rank_joint_full.json.gz ../joint/result.log)
(cd fast_latest; OPENBLAS_NUM_THREADS=1 python ../rank/source/combined_adaptive_row8_phase_matrix.py ../work/pure_matrix_rank_joint_full.json.gz ../work/pure_matrix_rank_joint_row8_phases.json.gz)
```

The `row8` phase family is all 72 allowed even pairs as in the existing
Joint71 proof; other 79 original cases unchanged. The total151 rows
remain coherent. Optional independent exact phase audit:

```sh
python rank/source/combined_adaptive_row8_phase_audit.py work fast_latest
```

2. Regenerate the original represented H cell histogram and stronger wheel
transfer receipts, or decompress the pinned exact receipts in `ledger/`:

```sh
gzip -dc rank/ledger/H_cell.log.gz > work/H_cell.log
gzip -dc rank/ledger/H_cell_extra_wheel_1e9.log.gz > work/H_cell_extra_wheel_1e9.log
gzip -dc rank/ledger/H_cell_extra_triple_1e9.log.gz > work/H_cell_extra_triple_1e9.log
python rank/source/H_cell_refine_log.py fast_latest/multi.log work/H_cell_extra_wheel_1e9.log work/multi_refined_wheel1e9.log
```

Independent regeneration uses `g++ -O3 -std=c++17 -fopenmp -I fast_latest`
for `H_cell.cpp` (run with `OMP_NUM_THREADS=1`), and `g++ -O3 -std=c++17`
for each `H_cell_extra_*.cpp`; run wheel/triple with argument `1000000000`.
The original aggregate histogram and every changed bin weight must match
exactly. The complete missing first moment is still paid at the old
upper bound. Independent bitset and phase audits are in the ledger.

3. Replay mixed-only interval DP with complete infinite suffix and pure
increment composition. This uses the shifted fixed cap law of the original
Key63_Ranks proof; adaptive cap only through q=251. For K=3 and K=5:

```sh
g++ -O3 -std=c++17 rank/source/combined_adaptive_rank_exact.cpp -o work/adaptive
for K in 3 5; do
  (cd fast_latest; python ../rank/source/combined_adaptive_rank_schedule.py "$K" 251 > ../work/K${K}.in)
  work/adaptive 2048 < work/K${K}.in > work/K${K}.log 2>work/K${K}.err
  (cd fast_latest; PAIR_REFINED_HIST=../work/multi_refined_wheel1e9.log PAIR_PURE_MATRIX=../work/pure_matrix_rank_joint_row8_phases.json.gz OPENBLAS_NUM_THREADS=1 python ../rank/source/combined_adaptive_rank_phase_compare.py ../work ../work/K${K}.log > ../work/K${K}_phase_exact.log)
done
```

The DP covers all6532 exterior primes through65521 and a complete analytic
suffix for larger primes; represented T grid size2048 is not a modulus
cutoff. Out-of-grid states are charged with proven full positive moments.

4. Replay all higher-rank costs under the same cap law, phase profiles and
wheel transfer. For K=3, direct ranks7 and above; for K=5, direct ranks8,
9 and10 (the script can evaluate these separately). The external rank
law function is reused with exact same source and block counts, while the
new row-coherent layer price charges actual normalized mass and same-row
profile before max. All class ranges outside the selected window are paid.

```sh
PAIR_EXTRA_WHEEL="$PWD/work/H_cell_extra_triple_1e9.log" PAIR_PHASE_MATRIX="$PWD/work/pure_matrix_rank_joint_row8_phases.json.gz" OPENBLAS_NUM_THREADS=1 python rank/source/combined_adaptive_rank_cap_phase_surcharge.py external_key63_ranks work work/K3_phase_exact.log 3 7
for r in 8 9 10; do
  PAIR_EXTRA_WHEEL="$PWD/work/H_cell_extra_triple_1e9.log" PAIR_PHASE_MATRIX="$PWD/work/pure_matrix_rank_joint_row8_phases.json.gz" OPENBLAS_NUM_THREADS=1 python rank/source/combined_adaptive_rank_cap_phase_surcharge.py external_key63_ranks work work/K5_phase_exact.log 5 "$r"
done
```

The reported reserves and density lower bounds must match `README.md` and
the exact compact ledgers. All calculations are integer or Python Fraction;
no native_decide or assumed final Lean statement appears here. This replay
verifies the numerical increment relative to the explicitly named earlier
source certificates. It does not eliminate the remaining forced projection
excess or independently discharge all prior source assumptions.
