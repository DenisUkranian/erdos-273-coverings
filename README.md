# Erdős Problem 273

[Problem statement](https://www.erdosproblems.com/273) · [Analytical Lean proof](ANALYTIC.md) · [Verification](VERIFICATION.md) · [Research certificates](research/) · [Status register](STATUS.md)

**Status: open.** This repository develops necessary conditions and formal obstructions for finite covering systems. It does not claim a solution to the unrestricted problem.

Can finitely many residue classes cover all integers when their moduli are **pairwise distinct** and of the form $m=p-1$, with $p\ge5$ prime?

## Main analytical direction

The new Lean development treats arbitrary finite products of CRT coordinates, including dense mixed constraints. For two axes of sizes $q,r$, let $x$ count blocked rows, $y$ common blocked columns and $Z$ the total additional mixed hits. The following joint budget certifies loss-free capped redistribution:

$$
\boxed{3rx+3qy+9Z\le qr.}
$$

[![Two-coordinate look-ahead: blocked rows, columns and mixed hits.](assets/dense-block.svg)](ANALYTIC.md)

At least two-thirds of each successive coordinate can be retained, with conditional density cap $3/2$. [DenseBlock.lean](DenseBlock.lean), [DensePotential.lean](DensePotential.lean) and [FiniteProducts.lean](FiniteProducts.lean) generalize this principle to arbitrarily many interacting coordinates. There is no exhaustive search in the new proofs.

The key remaining obligation is to prove a sufficient global comparison for **all** eligible mixed configurations; the criterion above is not automatically satisfied by every family.

## Results and proof status

| Result | Verification |
|---|---|
| Every covering requires at least **31** moduli with a prime factor above 7 | [Lean theorem](ThirtyOne.lean) · [Proof](RECTANGLE.md) |
| With just one extra prime beyond 7, uncovered density is greater than $1/1000$ | [Lean proof](TwoPrimes.lean) · [Argument](ROTATION.md) |
| The entire 7-smooth part misses more than $1/20$ | [Lean theorem](Smooth20.lean) · [Signed version](Cover20.lean) |
| Conditional cap tree for arbitrary finite products | [Lean theorem](FiniteProducts.lean) · [Analytical proof](ANALYTIC.md) |
| With two extra primes beyond 7, uncovered density exceeds $1/8000$ | [Computer-assisted](TWOAXES.md) |
| Every covering requires at least **18,219** rough moduli within the earlier finite cutoffs | [Computer-assisted](SPLIT.md) |
| Dense mixed interaction graph: cycles, at least three vertices in a vertex cover, and localized mixed-prime obstructions | [Computer-assisted](research/mixed-graph/README.md) |

The [complete verification register](STATUS.md) separates formal theorems, conditional comparisons and numerical inputs.

## Smaller finite necessary test

A screened cubic estimate reduces the earlier finite necessary test to

$$
m\le 2^{384},\qquad P^+(m)\le 2^{29}.
$$

For every hypothetical covering, the retained classes alone must miss at most $1.88108\times10^{-10}$ of the integers, subject to the inherited redistribution estimates. Proving a larger universal uncovered density for every placement in this finite pool would settle the question negatively. This remains open. [Proof and exact arithmetic](research/screened-cubic/README.md).

For the restricted family with at most one distinct rough prime per modulus, an independent calculation gives a lower density above $2.60869565\times10^{-10}$ at the same prime cutoff. [Scope and proof](research/single-axis/README.md).

## Reproduce the formal development

Lean 4.19.0, standard library only.

```sh
bash check.sh        # full Lean development and axiom audit
bash check-dense.sh  # new analytical modules only
```

[Verification instructions](VERIFICATION.md) · [New axiom audit](verification/dense-axioms-20261227.log). The optional [numerical supplements](research/README.md) are separate from the Lean build.

[Detailed earlier results and derivations](RESEARCH_NOTES.md) · [Historical profile and verification register](STATUS.md)

Denis Paliy · AI-assisted mathematical research for independent review.
