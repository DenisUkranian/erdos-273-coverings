# A finite necessary test for all covers

[The stronger count of 18,219](SPLIT.md) uses this argument with two rates and a correction for the initial mask.

Put $Q=2^{52}$ and $R=2^{768}$. Call a modulus **small** here if it is at most $R$ and all its prime factors are at most $Q$.

**Computer-assisted theorem.** In every finite cover by one class per distinct modulus $p-1$, $p\ge5$ prime, both assertions hold.

1. The small classes alone miss at most $486928/10^{15}$ of the integers.
2. At least **13,093** small moduli have a prime divisor greater than 7.

There is no restriction on the other moduli. The first assertion only needs distinct **even** moduli. The second uses primality. Neither uses the historical profile calculations.

In particular, a proof that every placement of the finite list of all admissible small classes misses more than $486928/10^{15}$ would settle the problem negatively. Adding any missing small classes can only decrease the missed fraction. This sufficient test has not been established. A near-cover alone gives no construction of a cover.

## Two products

Use caps $c_p$ for primes $p\le Q$. For the first assertion take all caps equal to 1. For the second take the [counting caps](COUNT.md) through 16384 and $4/3$ afterwards. Use $4/3$ above $Q$ in both arguments. Define

$$
W=\frac12\prod_{p\le Q}\left(1+c_p\frac{3p-1}{(p-1)^2}\right),
\qquad H=\prod_{p\le Q}\left(1+\frac{c_p}{p^{11/12}-1}\right),
$$

where both products are over primes. The following are rounded **upper** bounds. The last two columns are in units of $10^{-15}$.

| Caps through $Q$ | $W$ | $H$ | $27W/(20(Q-30030))$ | $H/2^{64}$ |
|---|---:|---:|---:|---:|
| Uniform | 1552014 | 400189488 | 465233 | 21695 |
| Counting | 611384528 | 624138580071 | 183268759 | 33834621 |

[Finite.py](Finite.py) sieves the 82,025 primes through $2^{20}$. For each $k=20,\ldots,51$ put $n=2^k$. There are at most $\lfloor 2n/k\rfloor$ primes in $(n,2n]$, since their product divides $\binom{2n}n\le2^{2n}$. Use that many copies of the factor at $n+1$ for each product. Both factors decrease with the prime at a fixed cap.

Use scale $10^{32}$. Round each factor and each multiplication up, including the multiplications in binary exponentiation. For $H$ use a lower bound $r/S$ on $p^{11/12}$ verified by $r^{12}\le S^{12}p^{11}<(r+1)^{12}$ with $S=10^{32}$. This verifies the entire table with integer arithmetic. [FiniteCheck.py](FiniteCheck.py) repeats the products with a linear sieve, binary root search, a different order of multiplication and scale $2^{128}$.

## All primes above Q

Use the [capped redistribution](NINE.md#loss-at-one-prime) on full prime powers, retaining the original mass scale. At each prime $q>Q$ use the quadratic bound $(4x/3-1/3)_+\le4x^2/3$. Here $x$ is the sum of the weights $q^{-j}$ of matching moduli $2d q^j$ with primes of $d$ below $q$. Each pair $(d,j)$ occurs at most once.

By the [cylinder bound](DISTORTION.md), a pair of earlier matches has mass at most $\prod_{p\mid [d,e]}c_p/(2[d,e])$, where $[d,e]$ is the least common multiple. This holds also for the uniform initial measure restricted to any surviving set. Sum over all $d,e$ with earlier prime factors. At each prime the number of exponent pairs with maximum $i$ is $2i+1$. Hence the local sum is $1+c_p(3p-1)/(p-1)^2$. The factor $1/2$ out front uses evenness and $c_2=1$. The two sums over $j$ give $1/(q-1)^2$. Thus the charge at $q$ is at most $4w/(3(q-1)^2)$, with running weight $w$ initially $W$. Multiply the weight after each step by $1+(4/3)(3q-1)/(q-1)^2$.

Apply the [telescoping inequality](GAP.md#3-every-prime-beyond-the-cutoff) starting at $Q$ instead of 20 million. The same wheel of 30030 gives $q_i-1\ge Q-30030+5i$ for increasing primes above $Q$ indexed from zero. This proves the penultimate column for a list of any length. Inserting unused prime powers up to the first cutoff is harmless.

## Very large moduli with no prime above Q

Write $C(m)=\prod_{p\mid m}c_p$. The full first-moment cost of one such modulus is at most $C(m)/m$. For uniform initial weights this is just its density. Under capped redistribution, the additional loss in the aligned bound at its largest prime $q$ is at most $c_q$ times its projected load averaged over earlier coordinates. This gives the same formula by [alignment](NINE.md#aligning-the-earlier-coordinates).

For $m>R$ we have $1/m\le2^{-64}m^{-11/12}$. Consequently

$$
\sum_{m>R,\ P^+(m)\le Q}\frac{C(m)}m\le
2^{-64}\prod_{p\le Q}\left(1+c_p\sum_{i\ge1}p^{-11i/12}\right)=2^{-64}H.
$$

This proves the last column without any bound on the exponents. The sum includes even and odd integers, enlarging the estimate.

## Concluding the two assertions

For the first assertion start with the uniform measure on a common period for the coordinates through $Q$. Remove all classes with largest prime at most $Q$. At most $21695/10^{15}$ of the mass missed by the small classes was removed by the very large ones. A covering must dissipate every remaining unit at primes above $Q$, losing at most $465233/10^{15}$. Addition gives the result.

For the second assertion start after all 7-smooth classes. The initial mass is at least $481/5000$ by the [density computation](DENSITY.md). Let $n$ count small moduli with largest prime above 7. At steps through $Q$ use the full aligned upper bound and split off the very large labels by the Lipschitz estimate above. The remaining charge is at most $0.08572573531002+n/1250000$ by [the fee calculation](COUNT.md).

The change of cap above 16384 does not alter this excess. Up to 16384 the caps agree. Afterwards each discarded label still costs at most $1/1250000$, since no cap exceeds 2. The retained groups have $d\le32\cdot1250000/q$ and their entire load is at most $40000000/(q(q-1))<1/4$, the new zero-loss threshold. The bound on $d$ still holds because each earlier cap is no larger than before.

For $n\le13092$ the total loss in units of $10^{-15}$ would be at most

$$
85725735310020+800000000\cdot13092+183268759+33834621
=96199552413400<96200000000000.
$$

This contradicts the initial mass. The proof uses one schedule. No monotonicity of later redistributed masses under deletion of earlier labels is needed.

## Verification

~~~sh
python3 Finite.py
python3 FiniteCheck.py
bash check.sh
~~~

For the second assertion also run the checks in [COUNT.md](COUNT.md). [Wheel.lean](Wheel.lean) and [Remainder.lean](Remainder.lean) give the general spacing and telescoping comparison. [Finite.lean](Finite.lean) proves the split, the bound on the actual missed count from a trace, and the final count inequality. The product computations, derivation of a numerical trace from the analytic estimates, and two input calculations in the counting argument remain external to Lean.
