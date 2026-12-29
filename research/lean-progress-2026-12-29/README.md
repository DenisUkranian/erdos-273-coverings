# Erdős Problem 273 — 29 December 2026 research checkpoint

**The unrestricted problem is still open.** This is a verified partial-results release, not a solution or a covering counterexample. It follows the 28 December checkpoint at commit `3c3602229ca8af20d1e687304c7c2441e3f550a0`.

## Current status

| Track | Verified result and scope |
| --- | --- |
| Individual inner-floor certificates | **13,700 / 13,700** canonical masks. The previous 13,566 plus 53 additional stronger-floor and 81 baseline-floor certificates are registered. The final two actual floor theorems for masks 5032 and 5026 passed Lean 4.19.0. |
| Unified inner theorem | Assembly of the individual certificates and the initial reduction is still underway. An individual certificate count is not an end-to-end theorem. |
| Complete external obstruction for selected masks | **24 / 13,700** under the stated inherited source reduction, with no restriction on external prime size, prime powers, mixed ranks or projected multiplicities. Computer-assisted mathematical proof with rational checking. |
| Original envelope inequality | A substantially stronger high-axis restoration lemma, but the remaining low-axis program has no universal lower bound. |
| General negative solution | **Open**. |

## 1. Inner certificates

The [inner registry](inner/BaselineExtraRegistry273.lean) was rebuilt after the last certificate completed. Its `all_keys` proof, and the independently compiled 53-case [strong registry](inner/AddedActualNightRegistry.lean), depend only on `propext`, `Classical.choice`, `Quot.sound`. The last two actual floor proofs are also independently kernel-checked, with the same standard axiom set. There is no `sorryAx` or custom axiom in those final proofs.

The two last large generated proofs and their successful per-module logs are in [5032](inner/EP273_Baseline96_5032_ExactLean_1254.zip) (1,719 modules) and [5026](inner/EP273_Last_Inner_Mask_5026_13700_Lean_1306.zip) (1,138 modules). The twelve `inner-delta-*.zip` shards contain the other newly registered generated source files and associated logs; extract all shards in the same directory. The [source index](inner/source-index.tsv.gz) maps files to archives. The previous checkpoint and the existing generic certificate modules are required context. The new aggregate bridge across all masks and source dependencies remains a distinct build obligation.

## 2. Unrestricted exterior for selected canonical masks

Here 'unrestricted exterior' means that, once the specified inner source law and mask are fixed, **no bound on the number, magnitude, power, or mixed rank of the remaining external primes is imposed**. This is a direct noncovering argument using surviving distorted mass, and is not an ordinary-density envelope theorem.

1. The original source law gave an all-history outside cost at most `151767641966451 / 10^15` ([proof and replay](artifacts/EP273_Full_Outside_Noncover.zip)); an independent accounting gives `154485699349837 / 10^15` ([audit](artifacts/EP273_Independent_Four_Mask_Unrestricted_Audit.tgz)). The four original unrestricted-outside mask IDs are 5, 6, 19, 119.
2. A hybrid source uses the original pair laws through 29 and singleton cap `150/120` on the fifteen primes 31–97. Its complete late-inner debit is at most `51084888330637 / 10^15`; the first all-exterior hybrid debit is `112344255934836 / 10^15`, giving five additional cases ([hybrid proof](artifacts/EP273_Hybrid_Five_Additional_Masks.zip), [source tests](artifacts/EP273_Nine_Sources_Through29.zip), [Lean numerical bridge](artifacts/EP273_Hybrid_Direct_Lean_Bridge_1258.zip)).
3. Rebuilding the 384 unary and 2,415 two-shift arithmetic histograms with the exact hybrid caps yields an all-history and infinite exterior debit at most **`84531066088698 / 10^15`**. Combining with the same late-inner debit gives **`135615954419335 / 10^15`** after 29. The directed-integer replay was repeated independently. The [24-case source census, mathematical argument, and replay](artifacts/EP273_24_Unrestricted_Masks.zip) give the following mask IDs and a minimum strict reserve of `561194086665 / 10^15` (mask 24).

```
5, 6, 8, 9, 10, 18, 19, 24, 26, 30, 31, 41, 42, 43, 55, 85,
119, 122, 124, 125, 126, 131, 138, 170
```

See [the exact 24-case ledger](cases.csv). This is **not** a 24-of-64 anchor-combination claim; masks and historical anchor combinations are different registries. Neither all remaining masks nor the full original statement is proved by the new outside threshold.

## 3. Why further structural work is necessary

* [A genuine scalar-source obstruction](artifacts/EP273_True_Scalar_Barrier_4961.zip): 91 pairwise distinct legal moduli with the exact mask 4961 have maximal source mass `3491539 / 31752000`, below .110. This invalidates an attempted universal scalar source bound, not the conjecture that no covering exists.
* [An independent real-prime alignment barrier](artifacts/EP273_Exact_Aligned_Floor_011028.tgz): even the ideal original-cap aligned model's unary first-power contribution through prime 211 exceeds .0110282411. Improving primality recognition in that fixed majorant alone cannot make its bound below .011. This lower bound is for the comparison model, not a lower bound on the actual loss of a covering.
* [High-axis restoration](artifacts/EP273_Canonical_AllMask_High_Restoration_Addendum.zip) gives a new sufficient reduction for the original ordinary-envelope inequality without dropping mixed supports or arbitrary powers. The required mean relaxed linear credit at cut `2^19` decreases to 2.948955674 and at `2^22` to 2.948562678. The low-axis optimization is still unproved, and the postulated universal envelope lower bound is not being asserted.
* [Saturated local envelope and signed CRT](artifacts/EP273_Saturated_Envelope_and_Signed_CRT.zip) supplies exact structural formulae and finite verification, not a universal numerical conclusion.
* [Additional formal structural lemmas](artifacts/EP273_Actual_Phase_Core_Lean_1303.zip) prove weighted hinge alignment, threshold splitting and rejection discounts, pure-literal and Boolean cube reductions, palette extinction, and compatible-coordinate repair. The standard Lean axioms only are used. These are tools for a new proof, not a proof that the remaining classes satisfy its sufficient numerical conditions.

## 4. Next obligations

Separate the remaining obstruction into mathematically testable classes: sparse exterior configurations that admit a credit or avoidance certificate, strongly mixed cores governed by actual common CRT phases, and dense shared-support configurations assessed across true surviving source fibres. Prove that the classes under consideration cover every hypothetical minimal covering; any residual complement must remain explicit until it is excluded. Assemble the complete initial reduction and internal Lean proof, then formalize the unrestricted external argument without external unproved claims.

For all archives in this checkpoint, see [SHA-256 manifest](SHA256SUMS). The release is intended for independent review and reproduction; it claims only the verifications specifically stated above.
