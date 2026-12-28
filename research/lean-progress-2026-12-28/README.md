# Erdős Problem 273 — Lean verification checkpoint (2026-12-28)

**Research in progress — not a solution of the unrestricted problem.**

This additive checkpoint publishes the Lean 4.19 source of the verified proof machinery and concrete certificate fragments developed for the negative covering-system approach. The repository's existing results and statements remain unchanged.

## Kernel-checked milestones

- Full original-to-mask reduction: all 13,700 canonical masks, including the exact raw bit-mask correspondence. `MaskFinalReduction273.normalize_to_mask_row`, `LiftedResidual273.normalize_to_lifted_mask_row`, and `MaskRawBinding273.rawAt_eq_rowWord`.
- Construction of the actual normalized CRT model, owner-stage allocation and indexed endgame. `MaskSourceEndgame273.original_from_indexed_masks` connects the original covering problem to an explicit **unproved quantitative source condition**. It is conditional, not a non-covering theorem without premises.
- Exact arithmetic of the finite source certificate blocks: 12,616 one-node smooth-floor comparisons, nine joint graph arithmetic certificates, and a formal finite reciprocal-mass bound for the 7-smooth tail. The actual-mask projection linkage and source loss bound instantiation are still under development.
- Exact prime roster through 65,536, six moment ledgers with 39,192 recurrence rows, and exact later prime roster through 4,194,304 (separate late-sieve bundle). The analytic suffix recurrence is certified for the stated initial moments; the full late finite-moment linkage is still in progress.
- General low/high source checkers for exact integer recurrence, divisibility, primality gates, valuation-law coefficients and rounded accumulation. Concrete pilots and scalar ledgers were checked; the full enormous source tables are not yet completely reflected in Lean.

The source development uses ordinary Lean kernel reduction and standard Lean axioms (propositional extensionality, classical choice, quotient soundness where needed). It does not use `sorry` or `native_decide` as proof substitutes. The source modules contain explicit hypotheses where mathematics remains incomplete.

## Reproduce and inspect

The numbered `sources-*.zip` bundles contain source files, all under a shared `src/` directory. Extract **all** numbered bundles to the same directory. The source manifest provides individual SHA-256 hashes and the dependency order; `build.sh` is a pinned-version sequential build driver. The optional late sieve and transfer pilot bundles preserve their own original generator, source, and tested rebuild script; the mask completeness bundle preserves its original rebuild layout.

From this directory with Lean 4.19.0 installed, run `bash build.sh`. The component modules were compiled individually during development; a cold rebuild of this newly assembled publication snapshot is pending. Large finite checks may require substantial CPU time and memory. The manifest lists any modules omitted from the flattened snapshot. The separate archives preserve the exact verified source for the late sieve even where the flat dependency picker could not include that generated layout.

**Remaining:** prove the actual quantitative source bounds for every legal normalized residual family; complete all outstanding support cases; instantiate the source bound to discharge the explicit premise of the final indexed theorem; then run an independent end-to-end Lean audit from the original statement. The numerical case counts reported during ongoing work must not be read as an unconditional formal proof.
