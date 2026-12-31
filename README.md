# Erdős Problem 273

## New local joint and ordinary-tail checkpoint — 31 December 2026 (afternoon)

**All 13,700 masks now pass through greatest prime factor 73**, with arbitrary ranks and powers, under the inherited analytical reduction. The stronger ordinary uncovered-density target > 2^-27 is also verified for all masks through 61. These are bounded-prime-support results, not a solution of Key 63.

**New Lean package:** 11 cleanly compiled modules prove the abstract joint weighted co-centering, outer stop-loss and compressed branch threshold. **Sharper ordinary-tail reduction:** conditional finite-core targets (r,b)=(26,286) or (25,300), replacing (28,359); the required full finite-core density bound remains open.

[Full checkpoint, proofs, exact replay and hashes](research/checkpoint-2026-12-31-through73/README.md).

## New local joint certificate — 31 December 2026 (after noon)

**All 13,700 masks now pass through greatest prime factor 61, without rank or exponent caps and without inherited global per-mask smooth floors.** A new branch-local joint smooth/exterior estimate was replayed twice, with 46,697 total nodes and no unresolved mask. The mathematical source assumptions are unchanged; this is a finite-prime-support obstruction, not the unrestricted Key 63 theorem.

[Exact local joint proof and verification package](research/checkpoint-2026-12-31-localjoint/README.md).

## Noon research and Lean checkpoint — 31 December 2026

**All 13,700 normalized masks excluded for greatest prime divisor at most 59, without rank or exponent caps, under the inherited mask/source reduction.** At cutoff 61, 13,695 pass and five remain. The unrestricted exterior classification is 3,727/13,700 conditional full-mask exclusions; no complete Key 63 theorem is claimed.

**Lean milestone:** the actual physical p31 fullcap numerator theorem, all 419 bins and 37,730 rows, has been kernel-checked (Lean 4.19.0, standard axioms only). The residual raw source and unrestricted problem remain open.

[Noon checkpoint: scope, exact archives, verification and remaining obligations](research/checkpoint-2026-12-31-noon/README.md).

## Computational checkpoint — 31 December 2026

**11,303 additional conditional key/mask exclusions across four- and five-anchor keys relative to the historical 54/64 checkpoint.** Key 61 has 28 masks remaining; keys 27 and 39 have 122 and 154. The incomplete 4826 search for key 61 has 1,315 exact outstanding continuation prefixes. A separate six-anchor study records 2,717 conditional continuation families, not whole masks. None of these computational results closes the unrestricted problem or a new entire key.

[Verified computational checkpoint, archives, generic Lean lemmas, and replay instructions](research/checkpoint-2026-12-31/README.md).

## Latest verified advance — 30 December 2026

**Uniform inner theorem proved in Lean: the actual 7-smooth residual is at least 9.6% of the common period for every one of the 13,700 reduction masks, under the explicit hypotheses of the theorem.** The complete source coverage and the actual-period theorem have been kernel-checked (Lean 4.19.0; stock axioms only).

**Second-stage source target: 0.012533733135746008.** The original 13,700 numerical decision trees were independently replayed, and both formerly difficult masks (4826 and 4961) pass the target directly without the supplemental reserve gain. The literal 13,700 source roots and normalized-family binding are now kernel-checked. The full source-density theorem and unrestricted mixed-prime exterior remain open.

[Read the new proof checkpoint and download the certificates](research/lean-progress-2026-12-30/README.md).


[Problem statement](https://www.erdosproblems.com/273) · [Analytical Lean proof](ANALYTIC.md) · [Verification](VERIFICATION.md) · [Research certificates](research/) · [Status register](STATUS.md)

[Lean formalization checkpoint (28 December 2026)](research/lean-progress-2026-12-28/README.md) — verified components and explicitly conditional source obligations.
[Evening research checkpoint (28 December 2026)](research/lean-progress-2026-12-28-evening/README.md) — weighted finite-product lemmas, first-dummy bounds, source accounting, and conditional six-prime progress.
[Consolidated late-night checkpoint (28 December 2026)](research/lean-progress-2026-12-28-night/README.md) — 13,566 verified inner floors, 144 compact transitions, 46-module Lean chain, rank-window necessary conditions and remaining open obligations.

[Research checkpoint (29 December 2026)](research/lean-progress-2026-12-29/README.md) — 13,700/13,700 individually kernel-checked inner floors, 24 unrestricted-exterior masks under the source reduction, new exact structural lemmas, and open universal obligations.

**The unrestricted question remains open.** This repository proves necessary conditions for a finite covering system and gives obstructions for restricted families.

Can finitely many residue classes cover all integers when their moduli are **pairwise distinct** and of the form $m=p-1$, with $p\ge5$ prime?

The local Lean model uses a finite list of distinct moduli (`l.Nodup`), [`eligible m`](Tail.lean#L6-L7) for $m\ge 4$ with $m+1$ prime, and [`coversZ`](Integers.lean#L4-L5) for all integer targets and residues. [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/017f9f77ee753c7a00de0171c9f73a19832b4e89/FormalConjectures/ErdosProblems/273.lean#L28-L43) formulates the question using `StrictCoveringSystem ℤ`. The results below use the local model and concern the $p\ge5$ question.

Here $P^+(m)$ denotes the largest prime factor of $m$.

## Main analytical direction

The Lean development treats arbitrary finite products of nonempty CRT coordinates. Each forbidden box must constrain at least one coordinate. For two axes of sizes $q,r$, let $x$ count blocked rows, $y$ common blocked columns and $Z$ the total additional mixed hits. The following bound suffices to redistribute the full mass under the density cap.

$$
\boxed{3rx+3qy+9Z\le qr.}
$$

[![Two-coordinate look-ahead: blocked rows, columns and mixed hits.](assets/dense-block.svg)](ANALYTIC.md)

At least two-thirds of each successive coordinate can be retained, with conditional density cap $3/2$. [DenseBlock.lean](DenseBlock.lean), [DensePotential.lean](DensePotential.lean) and [FiniteProducts.lean](FiniteProducts.lean) generalize this principle to arbitrarily many interacting coordinates. There is no exhaustive search in the new proofs.

The key remaining obligation is to prove a sufficient global comparison for **all** eligible mixed configurations. Applying the criterion requires verifying its budget for the blocks in question.

## Results and proof status

| Result | Verification |
|---|---|
| Every covering requires at least **31** moduli with a prime factor above 7 | Lean · [`Rotation.thirtyOne`](ThirtyOne.lean#L28-L30) · [Proof](RECTANGLE.md) |
| With at most one distinct prime above 7 across the entire family, uncovered density exceeds $1/1000$ | Lean · [`Rotation.uniform`](OneExtra.lean#L48-L50) · [Signed consequence](TwoPrimes.lean#L105-L108) · [Argument](ROTATION.md) |
| The 7-smooth part misses more than $1/20$ | Lean · [`RowProof.density20`](Smooth20.lean#L101-L104) · [Reciprocal mass for signed covers](Cover20.lean#L9-L13) |
| Conditional cap tree for finite products under the stated budget | Lean · [`FiniteProducts.capTree`](FiniteProducts.lean#L255-L259) · [Analytical proof](ANALYTIC.md#arbitrary-finite-dimension) |
| With at most two distinct primes above 7 across the entire family, uncovered density exceeds $1/8000$ | [Computer-assisted](TWOAXES.md) |
| Every covering requires at least **18,219** moduli with a prime factor above 7 within $m\le2^{768}$ and $P^+(m)\le2^{52}$ | [Computer-assisted](SPLIT.md) |
| The graph joining primes above 7 that divide a common modulus contains a cycle and has minimum vertex cover size at least three | [Computer-assisted](research/mixed-graph/README.md) |

The [complete verification register](STATUS.md) separates formal theorems, conditional comparisons and numerical inputs.

## Smaller finite necessary test

A screened cubic estimate reduces the earlier finite necessary test to

$$
m\le 2^{384},\qquad P^+(m)\le 2^{29}.
$$

For every hypothetical covering, the retained classes alone must miss at most $1.88108\times10^{-10}$ of the integers, subject to the inherited redistribution and fee estimates. The corresponding count at these tighter cutoffs is **at least 13,093** moduli with a prime factor above 7. Proving a larger universal uncovered density for every placement in this finite pool would settle the question negatively. This remains open. [Proof and exact arithmetic](research/screened-cubic/README.md).

If each modulus has at most one distinct prime factor above 7, a separate calculation gives an uncovered density above $2.60869565\times10^{-10}$ at the same prime cutoff. Here the prime may vary with the modulus. [Scope and proof](research/single-axis/README.md).

## Reproduce the formal development

Lean 4.19.0, standard library only.

```sh
bash check.sh        # full Lean development and axiom audit
bash check-dense.sh  # new analytical modules only
```

[Verification instructions](VERIFICATION.md) · [New axiom audit](verification/dense-axioms-20261227.log). The optional [numerical supplements](research/README.md) run separately. With Python 3.10+, `python3 ledger.py` checks the historical [profile counts](profiles.tsv) and row identities. Proving the recorded exclusions would also require the underlying search certificates.

[Detailed earlier results and derivations](RESEARCH_NOTES.md) · [Historical profile and verification register](STATUS.md)

Denis Paliy · AI-assisted mathematical research for independent review.