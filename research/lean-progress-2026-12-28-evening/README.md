# Erdős Problem 273: finite-product and source-accounting updates

**Research update, 28 December 2026. Problem 273 remains open.**

The problem asks whether the integers can be covered by residue classes with pairwise distinct moduli $p-1$, where $p\geq 5$ is prime. This package records progress toward a negative answer. It does not establish that such a cover is impossible, and it does not contain a counterexample.

## Results in this update

1. **Nonuniform adaptive weighting and finite iteration.** The finite literal-event framework now permits nonuniform coordinate weights. The normalized surviving mass has product upper bounds for arbitrary real rectangles. Reapplying the atomwise trim gives nonincreasing normalized positive deficits; monotonicity of partner saturation is derived from literal cylinder prices. This is finite iteration, not a convergence theorem.
2. **First-dummy mass accounting.** Ordered first-dummy events are disjoint. Real-deflation under monotone dummy substitution improves the surviving real mass without changing the rectangle upper caps. The Lean development gives the first-dummy mass inequality and strict survival criterion with explicit scalar charge certificates. The separate mathematical sharpness argument shows that the estimate cannot be improved using abstract dummy-pattern monotonicity alone.
3. **Exact source regrouping.** At the level of the 162-stage source ledger, the coarse residue-column evaluation and exact atom evaluation are regrouped into stage mode charges. The literal missing coefficient is exactly 55,438,272,242, with independently rounded terms. The corresponding scalar Euler-prefix equalities are checked in Lean. Occurrence-mass equality and actual semantic stage estimates remain explicit inputs.
4. **Necessary five-slot Hall deficit.** Under the previously certified common inner measure and outer product bounds, the numerical ledger gives $D_5\geq 3$ on a positive-density set of surviving inner points in any hypothetical covering system. It also gives conditional lower bounds on the number of high-rank moduli. These are necessary conditions, not contradictions for arbitrary $D_5$.

## Files

| Directory | Contents | Verification status |
| --- | --- | --- |
| [weighted](weighted/) | Finite literal-event, weighted rectangle, adaptive normalization and iterative monotonicity Lean sources | Previously checked with official Lean 4.19.0; replay script and original source checksums included. Application hypotheses remain explicit. |
| [first_dummy](first_dummy/) | Complete source dependency set for the weighted first-dummy mass and survival theorems | Previously kernel checked; an independent source replay script is included. |
| [sharpness](sharpness/PROOF.md) | Mathematical mass argument, optimal adjacent ordering, and sharpness in the larger abstract monotone dummy-pattern class | Mathematical proof only; no unverified Lean draft included. |
| [common_source](common_source/) | Source regrouping, stage interface, literal missing coefficient, and recursive Lean source dependencies | Prior Lean logs included. No full source-data equality or end-to-end claim. |
| [computational](computational/) | English mathematical summary, exact quick arithmetic checks, and compact input and output ledgers | Quick replay rerun successfully for this release; upstream inner-mass and outer-fee construction is not rebuilt by the quick replay. |

The Lean developments use official Lean 4.19.0 (commit 6caaee842e94). The reported theorem audits use only the standard axioms listed in the logs, or no axioms. The release preparation did not rerun the entire Lean build. No compiled object files are included.

## Replay

With Lean 4.19.0 on the path, run each Lean directory's `replay.sh`. These scripts compile source files in dependency order and generate local `.olean` files. A full common-source replay may take longer than the smaller general theorem developments.

Run `sh computational/replay.sh` with Python 3.10+ (assertions enabled) for the compact arithmetic checks. These check consequences of the input ledgers; they are not a fresh reconstruction of all upstream tables.

The key unresolved mathematical issue is a uniform obstruction for covering components with unbounded mixed Hall deficit or multiplicity. Neither the stronger finite-product lemma nor the verified numerical necessary conditions resolve that issue.

## Additional checked progress

- [Resolved-residue moment screen](resolved_screen/RESOLVED_SCREEN.md): the AM-GM estimate is applied before small-coordinate integration, with the maximum over resolved residues taken afterwards. The exact conservative moment multipliers improve to 0.413215334, 0.320234235 and 0.293386669 at orders 2, 3 and 4. C++ enumeration, exact-rational Python arithmetic and the earlier output log are included. This does not establish a new profile exclusion.
- [Compact transition status](transition_status/README.md): an unconditional first packed transition at prime 31 and a checked conditional local packed transition at prime 1021 in the 48 x 17 representation. These status excerpts do not certify the complete chain through all 162 stages.
