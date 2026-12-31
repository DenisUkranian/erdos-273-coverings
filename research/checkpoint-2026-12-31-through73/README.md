# Full-prime-support cutoff 73 and ordinary tail checkpoint — 31 December 2026

**Status: OPEN (unrestricted Erdős Problem 273 and Key 63).** This checkpoint records strong bounded-prime-support obstructions and a sharper conditional reduction to a finite core.

## Exact bounded-prime-support results
Using the same normalized-mask and inherited analytic source/distortion assumptions, all eligible distinct moduli with largest prime factor at most the indicated cutoff are allowed, with arbitrary ranks, powers, smooth components and residue assignments. The exact registries give:

| Cutoff | Verified excluded masks |
|---:|---:|
| 61 | 13,700/13,700 |
| 67 | 13,700/13,700 |
| 71 | 13,700/13,700 |
| 73 | 13,700/13,700 |

An independent direct-array replay and guard-only union of valid joint tree receipts verifies the registries in the download below. Different complete cap profiles are allowed per fixed branch; there is no splicing of stage coefficients from incompatible profiles. At cutoff 73, a single localopt schedule and no global smooth floors also gives 13,689 guarded successful masks; the remaining 11 are covered by the separately checked inherited-floor / weighted certificates in the guard-only union.

**Quantitative cutoff 61:** the local joint solver independently proves ordinary uncovered density > 2^-27 for all 13,700 masks without using inherited global per-mask smooth floors. The proof accounts for the normalized density cap product, C = 55788550416/9765625. The exact positive weighted mass target is the upward rounded C·10^12/2^27 = 42563287. All 13,700 cases pass (47,445 visited nodes). This lower bound applies only to the finite-prime-support subproblem, not to arbitrary moduli.

## Lean mathematical bridge

The new 11-module clean Lean 4.19.0 Std package proves the finite weighted branch stop-loss inequality, arbitrary monotone supermodular uncrossing to canonical nested layers, weighted occupancy cap envelope, outer hinge / additive conditional-hinge composition, and exact compressed numeric envelope. In particular it contains `weighted_jointFee_cocentered` and `rational_compressed_joint_threshold`. All supplied modules compile, without `sorry` or custom axioms. This is an abstract, same-source mathematical bridge; the physical source hypotheses, actual conditional distortion bound, and exhaustive branch/certificate binding for the full problem remain to be formally verified.

## Stronger ordinary tail reduction

Two exact alternatives under the inherited ordinary-tail analytic bridge:
- Greatest prime factor <= 2^26 and m <= 2^286: discarded total <= 7.316530212624962e-9 < 2^-27.
- Greatest prime factor <= 2^25 and m <= 2^300: discarded total <= 7.319157003243069e-9 < 2^-27.

The second uses exact prime residue moment sums, an AM–GM upper bound for dependent target products and a weighted mean / variation estimate; repeated prime powers and the infinite remainder are paid separately. The first uses exact segmented prime sums and the uniform filter. These reduce the previous (28,359) target, with a tradeoff in the prime cutoff versus modulus cutoff. The required ordinary density lower bound for either complete finite core remains unproved. They cannot be paired with the positivity result only through 73.

## Download
- [EP273_Joint_Through73.zip](EP273_Joint_Through73.zip) — Exact guard-only joint registry, all source profiles, quantitative q61 replay, deterministic rechecks.
- [EP273_BranchLocal_Stoploss_Lean419.zip](EP273_BranchLocal_Stoploss_Lean419.zip) — Eleven cleanly compiled Lean modules for the abstract weighted envelope and branch threshold.
- [EP273_OrdinaryTail25_26_verified.tar.gz](EP273_OrdinaryTail25_26_verified.tar.gz) — Ordinary density tail reduction, exact source tables, bounds, proofs.
[SHA256SUMS](SHA256SUMS)

Historical checkpoints are retained. No new unrestricted full-mask exclusions are claimed from the bounded-prime-support results. 
