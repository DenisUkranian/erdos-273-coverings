# Clipping the squarefree charge above thirty billion

This historical derivation is included to specify the upper price used in this replay. File and directory references below refer to earlier computational packages outside the repository. The final totals are reproduced in [price-totals](price-totals). The replay assumes the price and does not derive it.


The exact additional reduction is 434637124751 / 2^55, giving **B < 0.160761696225** and **L < 0.041944887847** before geometry. The verified interval contains 87 primes and 41,514,577 products.

This supplement is relative to the exact pre-geometry prices in prior.log, copied from the refined loss account following the 160775 archive. The affected per-prime prices in base.tsv come from the 160993 improvement. The subsequent far-prime changes involve only q above 20,000. The argument retains all hypotheses and dependencies of the predecessor, including its normalization and infinite tail. No upper limit is imposed on a covering system, its moduli, or their prime factors.

The file end names the final prime in a contiguous interval starting at 601 and ending at or before 1193. All other prices remain unchanged. The four columns in cost.log give q, the extra deduction in units of 2⁻⁵⁵, the running deduction and the running count of products. Exact updated prices and rounded upper bounds in trillionths are in totals.

## Local term and separation from prior credits

In the unrestricted nested model use independent exponents with tail probability c_p/p^a at integer a ≥ 1, where c_p is one through 7 and 3/2 from 11 to q. Let D be the product on primes through 13 and R the product over primes strictly between 13 and q. Retain only even D ≤ 170, squarefree R with k = ω(R) between 3 and 13 and the first exponent at q. For each divisor ℓ of R set b = qℓ and require

    30,000,000,000 < b ≤ 120,000,000,000.

Write N for the number of even divisors d of D for which db+1 is coprime to 15015. Only these N candidates are needed. The mass on even D includes the parity factor. Before removing composite candidates the term, per divisor and averaged over D and R, is

    3/(2q) · max(N − u,0).

We use the earlier squarefree threshold lemma from run7/run6/pack5/New/Proof_UA.md and run7/Merge/new_base/README_UA.md in the kernel1610 lineage. In its notation b exceeds L_q, and the lower and upper thresholds are t and θ. Here

    t = (q−1)/(3·2^k),
    j = k(k−1)/2 for q < 997 and zero otherwise,
    r = 2^k − 1 − k − j,
    θ = t · (16r + δ(k+1) + (δ−1)j)/(16r).

The parameter δ is 5 for q ≤ 745, 6 for 745 < q ≤ 991 and 7 above. At q = 997 use θ = t. Then t ≤ u ≤ θ, including the uniform alternative. Indeed a divisor containing only the donor number of primes has b ≤ q³ when q < 997 and b ≤ q² otherwise. Neither can reach this interval. The threshold transfer increases the other terms by at most the stated factor.

The following checks delimit the old computations on this region.

* The exact grouping and small-product corrections through Tail3, T4, Sieve/groups and Merge act below the lower cutoff in b. The direct test New/slice ends at ten billion. The two task files in Merge/new_base and Merge/new_base/next stop at thirty billion for 601 through 1193. Their larger extensions at smaller q end at q = 599. Extra/jobs also stays below thirty billion on our q interval. The Cut treatment for b above L_q requires D greater than ten million.
* The remaining squarefree sieve prices are linear per excluded candidate. The base tests in Tail3 and New/extended use primes at most 59. Sieve/beyond uses divisors through 229 and a base-two Fermat test for d ≤ 24 with b at most fifty billion. See Sieve/batches and Sieve/check.py. More/reach and More/reach2 use primes through 337 without a Fermat test. The upper ranges in More/batch and More/batch2 need no further exclusion because these linear debits are allowed for below. At q = 997 all these particular squarefree extensions are absent, as in the exception in New, Sieve and More.
* The IndexMerge, Common dyadic and single-square improvements through 160993 affect repeated exponents in R on this prime interval. These events are disjoint from squarefree R. Corrections involving primes above 20,000 have separate q. Geometric deductions remain available because they use lower bounds on actual admissible labels at the same distortion constants. Here the removed candidates are proved composite. The pre-geometry estimate still bounds the full nested loss with true labels.

## Additional deduction

Let m count candidates among the N that have a prime divisor through 337 or violate the base-two Fermat congruence. All numbers tested are odd and larger than 337. Let m₀ count the union of trial-division hits and, only if b ≤ 50 billion, the Fermat failures for d ≤ 24. At q = 997 set m₀ to zero. This is a superset of the candidates eligible for any earlier linear credits in the region, even when a selected earlier computation did less work.

Put P(u) = max(1 − u/N,0) for N positive. The loss drops by min(m,max(N−u,0)) upon removing the m composites. The sum of earlier linear credits is bounded by m₀P(u) on the same mass. Consequently the additional deduction is at least

    min(G(t),G(θ)) + (m−m₀)P(θ),
    G(v) = min(m,max(N−v,0)) − mP(v).

Indeed G is nonnegative. On [0,N] it is the minimum of two affine functions and hence concave. On [N,∞) it is zero. Therefore its minimum on the threshold interval occurs at an endpoint. The other term follows from monotonicity of P. Zero candidates yield zero deduction. These inequalities apply before expectation and respect any maxima among the prior alternatives. The tests for repeated primes never have to be compared with this deduction.

## Integer verification

The implementation uses the inherited model.h and comm6.h from More. Let S = 2^55. The exact probability of V_p = a is 1−c_p/p for a = 0 and c_p(p−1)/p^(a+1) otherwise. Grid rounds the mass of each D down in units of 1/S. For each q the polynomial

    ∏ (a_p + b_p x),   a_p = 1−3/(2p),   b_p = 3(p−1)/(2p²)

runs over 17 ≤ p < q. Its coefficient at k is the probability of a squarefree R with k prime factors. To require a specified p in ℓ, replace a_p + b_p x by b_p, lowering the target index by one. For input coefficients Fᵢ the resulting coefficients obey

    Tᵢ = (Fᵢ − Tᵢ₋₁)b_p/a_p,   T₋₁ = 0.

The lower endpoint uses the upper endpoint of the subtracted term, zero if the difference is negative, and a lower rounded ratio. The upper endpoint reverses these choices. Poly.take stores bounds on the ratio on the 2^64 scale. The increasing order in visit enumerates every squarefree ℓ uniquely. Products evaluated before cutoff stay below 120·10⁹ times 1193. The probabilities retained for each b are lower bounds on the joint probabilities, without normalizing by the number of choices.

A bit represents an even divisor. For each unit z modulo 15015 and each D the precomputed state contains exactly the admissible bits with d dividing D. The trial division computation uses A = ceil(2^64/p), so floor(bA/2^64) = floor(b/p) since b p < 2^64. The Fermat test works modulo n = db+1 using the factor 2^64 for residues. The five iterations r ← r(2−nr) starting at r = n double the number of correct bits from at least three, since n is odd. Thus inv = −r gives n·inv ≡ −1 modulo 2^64. The reduction adds to x a multiple of n cancelling its low word. Division by 2^64 and one subtraction give the required residue because x < n² and n < 2^62. All unsigned low-word operations here are intentional.

The two price terms are rounded down separately on scale 2^28 including D mass, before multiplying the second by m−m₀. The finite grid has 55 values and less than 2S total weight counting even divisors with multiplicity, as verified by the formula for kept. Its per-k sum therefore fits 32 bits. In calculating G each denominator factor N is below 32, and the denominator of θ is at most 48·2^26. Products including S and two factors of N fit 128 bits. At the outer step the weighted number of divisors of R retained is at most 2^13, giving less than 2^13 · S · 2^29 before multiplication by 3. The final division rounds down into units of 1/S per q.

Run bash verify.sh for the ledger checks and MODEL=1 bash verify.sh to regenerate cost.log on one CPU. Python audit.py can additionally receive the refined account file and the parent improvement/charges.tsv as two arguments to compare the inputs. All computations here concern only the new deduction. No independent replay of the prior price or prior profile exclusions is claimed.

As a second enumeration, audit.py counts products by the possible final prime using two bisections per proper prefix. This independently checks the fourth column at every prime. It does not replace the full arithmetic replay.
