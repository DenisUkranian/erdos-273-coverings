# Grouped kernel-checked smooth-tree certificates

This directory adds an independent data-driven certificate assembly layer for the existing smooth lower-bound branch trees in Erdős Problem 273. It does not add a new mathematical exclusion of key 63 or assert that the entire problem is solved.

## Verified scope

- `lean/SignedGroupedTree.lean` checks path periods/subsets, exact orbit representative completeness, and bottom-up certificate induction.
- `lean/SignedGroupedCheck.lean` checks each local leaf or branch, including all forced scalar prunes, source cost and strict earlier-child index, exact child depth and class list, and removal of precisely the selected branch modulus. `table_sound` turns a checked flat registry into the original `good` predicate.
- `lean/SignedGroupedCompact.lean` uses the independently proved zero-fee elimination and shared depth-dependent fee table in the sibling `masks/` section. The equivalence with the original charge is checked by Lean, not assumed from a numerical table.
- `lean/SignedCompressedState.lean` and `SignedCompressedLiteralState.lean` supply actual signed inclusion-exclusion state semantics from checked literal data. The latter preserves literal branch-projection rows while computing all other rows, avoiding redundant packed-vector computation in forced prunes.
- `lean/SignedGroupedSplit.lean`, `SignedGroupedCachedForce.lean` and `SignedGroupedLiteralSplit.lean` support bounded independent proof chunks, literal path-index bounds and once-per-tree forced-label inventory checks. Their generic soundness theorems have been kernel checked; the concrete larger split replay is not claimed complete here.
- `lean/SignedMemoVector.lean`, `SignedMemoState.lean`, `SignedMemoLiteralState.lean` and `SignedGroupedMemoSplit.lean` justify a shared normalized unsigned packed-vector cache. Every cache value is checked against the actual source mask; every implicit lookup is checked for its literal shape and exact signed scale. The generic soundness theorems passed Lean. A concrete memoized replay was generated, but has not yet been kernel checked end to end.

The included actual pilot `pilot5381/SignedGroupedCompressed5381.lean` proves the original source predicate for mask 5381 at threshold 103900/1000000. It includes 20 nodes and checks all state semantics and grouped branching without individual node or proof imports. Lean 4.19.0 reported for its final theorem precisely `[propext, Classical.choice, Quot.sound]`. This was a replay of an existing closed source mask, not a new mask exclusion. The measured wall time was about 59 seconds in the shared execution environment, not a portable performance guarantee.

## Replay

Use Lean 4.19.0 (commit `6caaee842e94`). This section builds on the original source registry, CRT/smooth source lemmas, and the exact inventory/fee tables in the sibling `masks/lean/` release section. Build those dependencies first. The script `replay.sh` compiles the grouped modules in dependency order, then the static data and actual compressed pilot. Additional prebuilt original source dependency paths can be supplied in `BASE_LEAN_PATH`. No `olean` files or native-decision proof shortcuts are distributed here.

The three Python generators in `tools/` are reproducer source for the original trace workspace layout: `d26/smooth_trace.tsv`, `d26/orbit_key_context.bin`, and the generated static/state literal source files. They parse the authoritative trace and assert path, period, live count and branch data consistency; nevertheless the generator is not part of the trusted proof. All returned Boolean certificates must still pass Lean. The included pilot already supplies its generated compressed data, so it does not require regenerating the trace.

`generate_grouped_memo.py 5381 4 128` produced 5,526 signed term-row incidences and 1,279 distinct normalized shapes, with approximately 3.9 MB of cache literal source. The exact per-cache arithmetic was independently generated and checked in Python; the resulting Lean source has not yet been concretely replayed, so the metadata is a diagnostic, not an extra certificate. The branch-vector and memoized optimizations preserve the same mathematical bound. They are not evidence that any outstanding masks have already been discharged.

## Additional conditional routing theorem

`BLOCK_ROUTING_DUAL.md` proves arbitrary finite block routing through literal projection unions and the dual weighted-transport formulation, with a randomized threshold rounding factor at most `min(k/2, r_max)` and exact factor one for bipartite cross supports. It also gives a deterministic nonlinear budget sweep. This is a general mathematical conditional theorem, not a source-integrated numerical closure of the six-anchor branch; the global fractional routing feasibility remains unresolved.
