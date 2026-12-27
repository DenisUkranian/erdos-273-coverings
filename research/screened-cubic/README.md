# EP273 — screened cubic tail and smaller finite necessary test

This is an extension of the computer-assisted necessary test in FINITE.md of
EP273_Universal_20261227.zip, not a solution of Erdős #273. Its starting
redistribution, aligned exponent law, 7-smooth density and fee estimate are
the hypotheses/results of that archive. It does not depend on the historical
19-profile ledger. The new arithmetic is independent of that ledger.

## Result

Let a finite covering use one class per distinct modulus m=p-1, p>=5 prime.
Write Q=2^29, and use either of the cutoffs below. Subject to the previously
established redistribution and fee estimates, the retained classes alone
miss at most the following fractions, and at least 13,093 retained moduli
have a prime factor greater than 7.

| Maximum retained modulus | Largest prime factor | Upper missed density |
|---|---|---|
| 2^360 | 2^29 | 435106 / 10^15 |
| 2^368 | 2^29 | 293964 / 10^15 |
| 2^384 | 2^29 | 188108 / 10^15 |

Compared with the previous cutoffs 2^768 and 2^52, the largest prime cutoff
is smaller by 2^23=8,388,608. The 2^360 modulus cutoff is smaller by 2^408.
The stronger density test at 2^384 improves the previous missed-density
threshold 486928/10^15 to 188108/10^15. A universal lower bound larger than
the appropriate threshold would solve the problem negatively. No such
lower bound is supplied here.

## Screened cubic moment

Use the notation and conditional alignment argument of FINITE.md and
NINE.md in the input archive. At q>Q write m=2dq^j. One matched label costs
at most q^{-j}. Put X=Σ_{d|n}Σ_j q^{-j} over admissible labels, where n
has the aligned earlier exponent law after removing one factor of 2.
The law has mass 1/2, and its independent exponents have tails
Pr(E_p>=e)=c_p/p^e for e>=1. The caps on 2,3,5,7 are 1, including the
memoryless exponent after removing the factor 2.

For a cap c=2, (2X-1)_+ <= (32/27) X^3. Indeed
32x^3-54x+27=(4x-3)^2(2x+3) for x>=0.
For c=4/3, (4X/3-1/3)_+ <= (256/81)X^3, since
256x^3-108x+27=(8x-3)^2(4x+3).

Separate n into its 2,3,5,7 part and the other factors. Let e=(a,b,c,d)
be the exponents of 2,3,5,7. Define H(e) to be the maximum, over all
t coprime to 105, of the number of tuples
0<=i<=a,0<=j<=b,0<=k<=c,0<=l<=d satisfying
gcd(2*t*2^i*3^j*5^k*7^l+1,105)=1.
For each fixed divisor of the other part and each positive exponent of q,
the multiplier t is a unit modulo 105. Since q>Q, a prime 2d q^j+1
cannot equal 3,5 or 7. Consequently, only H(e) of the smooth divisors can
be admissible, uniformly in every remaining divisor and exponent. Thus
X <= H(e) tau(n_other)/(q-1). With the cubic moment
W3=(1/2) product_p [1+c_p*(7p^2-2p+1)/(p-1)^3],
we get E[X^3] <= rho W3/(q-1)^3, where
rho=E[H(e)^3]/E[tau(n_smooth)^3].

The factor follows by summing the increments
(e+1)^3-e^3=3e^2+3e+1 against c_p/p^e.
Compute H on the 31*19*13*11=84,227 exponent box using residues modulo 105.
Two independent programs produce byte-identical tables. Outside the box
bound H by tau. Each probability has the exact geometric value
(p-1)/p^(e+1); the complete third moment of e+1 is
p(p^2+4p+1)/(p-1)^3. The exact rational upper bound on rho is

83418697790789375825661234427471420373 /
244565399704829254542691200000000000000 < 3411/10000.

The smooth screening factor is valid at *every* larger prime regardless
of the prime's residue, the number of labels, or the exponent sizes.

## Exact products and tail bounds

Take all caps through Q equal to 1 for the density test. For the counting
test keep COUNT.md's caps through 16384. For 2^s < p < 2^(s+1) above
16384, set c_p=1+1/2^(2s-26). This is no larger than the previous caps.
The retained-group load from COUNT.md/FINITE.md is at most
40000000/[p(p-1)]. It is below the new zero-loss threshold
1/(2^(2s-26)+1): indeed p(p-1) >= 2^s(2^s+1) >
40000000*(2^(2s-26)+1) for s>=14. Thus the same fee excess upper bound
0.08572573531002 and fee 1/1250000 apply through Q, including the removal of
large labels by the Lipschitz bound. All earlier caps are no larger than
in the input argument and each c_p<=2. This modification only affects
steps beyond the finite optimization (which ends at 10000).

For q in (Q,2^33] use c_q=2; after 2^33 use c_q=4/3.
Both are legal redistribution caps. Compute initial W3 through Q and
H8=product_{p<=Q}(1+c_p/(p^(7/8)-1)) by exactly sieving primes through
2^20. Use 16 equal subintervals in every dyadic block from 2^20 to
2^33, exactly counting primes in each interval. The same 208 endpoint
counts are verified by two independent prime-counting algorithms.
For all primes in a subinterval, replace the factor by the factor at the
lower endpoint (decreasing in p for a fixed cap). These intervals never
cross a cap discontinuity. All products and powers are rounded upward
at scale 10^32, with an independent check using scale 2^128.

Within each subinterval (l-1,r], bound the running third-moment product
by its end value and every denominator (q-1)^3 by (l-1)^3. Charge the
number of primes in the interval times 32/27 times this ratio, then
apply the smooth factor rho.

For all subsequent primes, group q into (n,2n] with n=2^s, s>=33.
As in FINITE.md, C_s<=floor(2n/s) because the product of primes in
(n,2n] divides binomial(2n,n)<=2^(2n). The local increment
(e+1)^3-e^3 is at most 7*4^(e-1) for e>=1, so the product factor is at
most 1+(28/3)/(q-4). Thus the running weight growth in a block is <=
exp(56*n/[3*s*(n-3)]) < exp(3/5) < 2.
For the last inequality, exp(x)<=1+x/(1-x/2) for 0<=x<2, since
k!>=2^(k-1) for k>=1. Starting with weight W at n=2^33, charge block i
by (256/81)*2^(i+1)*W*2*n_i/(s*n_i^3), with n_i=2^i*n.
The geometric sum gives the bound 8*(256/81)*W/(s*n^2).
Multiply it by rho as before. This bound covers an unrestricted
number of primes and labels.

For moduli m>2^B with prime divisors <=Q, the same first-moment inequality
as in FINITE.md, but with Rankin exponent 7/8, bounds loss by H8/2^(B/8).
For each local factor the checker obtains r=floor(S*p^(7/8)) by three
integer square roots of S^8*p^7, explicitly validating r^8<=S^8*p^7<
(r+1)^8. It rounds factors, multiplications, and final charges upward.

## Numerical results and conclusion

The following units are 10^-15; both rounding scales return the same
values.

| Test | B | Prime tail | Size tail | Sum |
|---|---:|---:|---:|---:|
| uniform | 360 | 152822 | 282284 | 435106 |
| uniform | 368 | 152822 | 141142 | 293964 |
| uniform | 384 | 152822 | 35286 | 188108 |
| counting | 360 | 552084475 | 4010820 | 556095295 |
| counting | 368 | 552084475 | 2005410 | 554089885 |
| counting | 384 | 552084475 | 501353 | 552585828 |

A cover using at most 13,092 retained rough labels would have loss, even
at B=360, at most 85725735310020 + 13092*800000000 + 556095295 =
96199891405315 < 96200000000000, contradicting the inherited U7>=481/5000.
The larger B choices only reduce the size tail. The uniform density
conclusion follows from the two tail bounds exactly as in FINITE.md.

## Replay

Run 'bash check.sh'. The prime-counting implementations use respectively
Lehmer's standard formula and the Eratosthenes-style sieve of distinct
quotients floor(x/i), deleting multiples of each next prime while retaining
the prime itself. The smooth implementations use respectively modular
histograms and independent four-dimensional prefix sums. The proof of the
redistribution and count inputs is not re-formalized here; no new Lean
verification or profile exclusions are claimed. The original Finite.py,
FiniteCheck.py and ledger.py were separately replayed successfully before
this extension. The original archive remains unchanged.

### Repository packaging

The large deterministic table is intentionally not checked into the
repository. The local check script regenerates it in a temporary
directory, compares its original SHA-256, and then verifies the
compact reference outputs. The mathematical statement and inputs
are unchanged from the checked private certificate. These scripts
are optional computational supplements, not inputs to the Lean
check. See the [research index](../README.md).
