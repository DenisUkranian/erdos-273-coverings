# Two bounds for the ordered prime divisors

**Computer-assisted theorem.** For a finite cover by one residue per distinct modulus $p-1$, $p$ prime and at least 5, let $q_1<q_2<\cdots$ be all prime divisors above 7 of the moduli. Then $q_{11}\le2500$ and $q_{12}\le14000$. This holds for every placement, including all 19 tracked profiles. No bound on the number of classes, period or exponents is assumed. The historical loss ledger is not used.

## Proof

For the respective pairs $(K,H)=(10,2500),(11,14000)$ assume at most $K$ primes occur in $(7,H]$. Pad to exactly $K$ with empty steps. Expose the primes in increasing order. By the [density calculation](DENSITY.md) the mass after deleting the 7-smooth classes is at least $481/5000$. The [redistribution identity and alignment](NINE.md#loss-at-one-prime) bound the mass lost at a prime $q$ by
$$
\sum_n\pi(n)\left(c_q\sum_{d\mid n}\sum_{j\ge1}
  \frac{[2dq^j+1\text{ prime}]}{q^j}-(c_q-1)\right)_+ .
$$
Here the mandatory factor 2 has been removed, $\pi$ has mass $1/2$, and its normalized law has independent exponent tails $c_p/p^e$ at the earlier primes. Through 7 put $c_p=1$. In the first $K$ positions above 7 use the first $K$ entries of
$$
(166,171,174,175,196,197,196,200,208,220,229)/100.
$$
Use $7/4$ for $H<q\le20\,000\,000$ and $5/4$ thereafter. The caps depend only on prime rank and range. The loss would have to exhaust the initial mass.

### A sieve for unknown earlier primes

Split according to the exact subset present through a cut, starting at 23. In each position treat the earlier primes beyond the cut as unspecified. For $q<199$, write $D$ for the largest power of $q$ at most $2\cdot10^9$. For each $d\le Y$ made only of specified primes (including those through 7), reject a term when
$q^j\le D$, $dq^j\le5\cdot10^{13}$ and $2dq^j+1$ is proved composite by trial division through 97 or failure of the base-two Fermat test. Let $R(d)$ be the sum of $q^{-j}$ rejected and zero on all other inputs. For $q\ge199$ put $R=0$ and use 199 as the current prime in all upper bounds.

Write $n=sb$ with $s$ 7-smooth and $b$ coprime to 210. Define
$$
h(s)=\min_{t\in(\mathbb Z/105\mathbb Z)^\times}
\#\{f\mid s:\gcd(2ft+1,105)>1\}.
$$
For each $v\mid b$ containing an unspecified prime, at least $h(s)$ terms $d=fv$ are composite for every $j$. Indeed $t=vq^j$ is a unit modulo 105 and the successors exceed 7. For $q\ge199$ use **every** $v\mid b$. Write $B(n)$ for $h(s)$ times the number of applicable $v$. This second deduction is disjoint from the first.

With $x=\min(q,199)-1$, an upper bound on the inner double sum is
$$
X(n)-B(n)/x,\qquad X(n)=\tau(n)/x-\sum_{d\mid n}R(d).
$$
This majorant is independent of the identities of the unspecified earlier primes and nondecreasing in their exponents. Each new divisor $v$ contributes $(\tau(s)-h(s))/x\ge0$. The order of operations matters here. Use the sieve conceptually for every $n$, then couple each unspecified earlier prime to the smallest possible prime at its position after the cut. The cap in that position stays fixed, so each exponent can only increase. Truncate deductions only after this substitution.

### Finite bound at a position

Set $c=c_q$ and $T(d)=\prod_{p\mid d}c_p/(2d)$, with the denominator outside the product. The upper charge is
$$
\frac{c}{2x}\prod_{p\text{ earlier}}\left(1+\frac{c_p}{p-1}\right)
-c\sum_{d\le Y}T(d)R(d)
-\sum_{n\le Y}\pi(n)\min\left(cX(n),c-1+\frac{cB(n)}x\right).
$$
Indeed the first term sums $c\tau(n)/x$ exactly, the second removes the individual rejections by divisibility, and the last uses $(a-b)_+=a-\min(a,b)$, dropping a nonnegative deduction at $n>Y$. The geometric sums include arbitrarily high powers.

[Twelve.cpp](Twelve.cpp) rounds the initial moment up and the two masses $T(d),\pi(n)$ down at scale $10^{15}$. For a local exponent zero the atom factor is $1-c_p/p$. At positive exponent $e$ the atom and divisibility factors are $c_p(p-1)/p^{e+1}$ and $c_p/p^e$. It accumulates the rejections with denominator $D$ by the divisor transform, adding the value at $n/p$ into that at $n$ in increasing exponent order for each prime. It uses the same transform for $h$. All final deductions round down.

For the unknown positions, maximize over the next prime by taking the running maximum of preceding costs permitting that choice. Advance one index, allowing only the last symbol 199 to repeat. The earlier replacement list depends only on the position and the specified subset. Thus keeping the largest preceding cost is sufficient. The program refines entries on a maximizing path using $Y$ from $10^6,10^7,10^8,10^9,24\cdot10^9$. The minimum of valid prices at a position remains valid. When refinement stops above budget the next prime is fixed as present or absent and both children must pass.

### Every later prime

Use the [sifted third moment](TEN.md#a-sifted-third-moment) with smooth factor at most 317. With $p_i$ the $i$-th prime above 7 and $c_i$ the cap in position $i$, the initial moment is at most
$$
317\prod_{i=1}^K\left(1+c_i\frac{7p_i^2-2p_i+1}{(p_i-1)^3}\right).
$$
Each factor decreases in the prime. The two ceilings are 52,791 and 71,881. For each prime $q>H$ through 20 million the current moment pays $343/(243(q-1)^3)$ times its value, then grows by $1+7(7q^2-2q+1)/(4(q-1)^3)$. The [terminal bound](COMPACT.md) at 20 million costs $5/19969970^2$ times the final moment for any finite continuation. [TwelveCheck.py](TwelveCheck.py) evaluates this recurrence backwards with ceiling at scale $10^{27}$ and independently forwards at $10^{36}$.

All entries below are in units of $10^{-15}$.

| $K$ | Early budget | Later, backwards | Later, forwards | Gap using the larger cost |
|---:|---:|---:|---:|---:|
| 10 | 94140000000000 | 2039238139554 | 2039234999638 | 20761860446 |
| 11 | 96140000000000 | 58958947475 | 58958489451 | 1041052525 |

For ten positions 56 leaves cover all $2^{10}$ codes, with maximum 94139067271316. For eleven positions 78 leaves cover all $2^{11}$ codes, with maximum 96139171669376. Each maximum is rounded up to the early budget used in the table.

Both gaps from $481/5000$ are positive, proving the theorem. Applying it to an irredundant subcover, the [incidence theorem](PrimePowers.lean) forces at least $1+\sum_{i=1}^{K+1}(p_i-1)$ distinct moduli containing a prime in $(7,H]$. These counts are 301 and 353 respectively.

## Reproduction

~~~sh
python3 density.py
g++ -O3 -std=c++17 -DEARLY_TEN Twelve.cpp -o /tmp/ep273-ten-positions
g++ -O3 -std=c++17 Twelve.cpp -o /tmp/ep273-eleven-positions
/tmp/ep273-ten-positions > /tmp/ten.log
/tmp/ep273-eleven-positions > /tmp/eleven.log
python3 TwelveCheck.py /tmp/ten.log /tmp/eleven.log
bash check.sh
~~~

[Sift.lean](Sift.lean) proves the unit-residue rejection lemma and a weighted clipping inequality. The binary code reads prime presence from 11 onwards, most significant bit first. Each leaf is the interval of all codes beginning with its specified bits. [RankTree.lean](RankTree.lean) and [Twelve.lean](Twelve.lean) check the partitions, comparisons given the stated upper and lower inputs, and incidence consequences given the ranks. The Python checker ties the intervals and prices to the C++ output. The density enumeration, application of alignment, computation of the individual prices and numerical moment bounds are external to Lean.
