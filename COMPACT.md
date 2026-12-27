# How much must bounded moduli cover?

**Computer-assisted theorem.** Suppose a finite family of distinct moduli $m=p-1$ with $p\ge5$ prime covers the integers with one residue per modulus. Let $A(b,y)$ be the union of its classes with $m\le2^b$ and largest prime divisor at most $y$. Write $U$ for the density missed by $A(b,y)$.

For example, $U\le0.037957361812905$ for $(32,509)$ and $U\le0.001906202652366$ for $(64,11657)$. The latter classes must cover **at least 98%** of the points missed by the entire 7-smooth family, including its arbitrarily large moduli. This follows since the [smooth search](DENSITY.md) leaves at least $481/5000$ and $0.001906202652366 < 0.02\cdot481/5000$.

The next table gives upper bounds in units of $10^{-15}$. The last column gives the minimum percentage of 7-smooth holes covered by $A(b,y)$. The bound on $U$ itself does not use the smooth search. There are no restrictions on omitted classes. The argument uses no parity profile or historical loss estimate.

| $b$ | $y$ | Size cost | Prime cost through 20 million | Later primes | Upper bound on $U$ | Holes covered |
|---:|---:|---:|---:|---:|---:|---:|
| 23 | 173 | 32,705,564,675,827 | 58,521,159,801,639 | 114,057,776,912 | 91,340,782,254,378 | 5.0% |
| 24 | 173 | 24,510,342,004,334 | 58,521,159,801,639 | 114,057,776,912 | 83,145,559,582,885 | 13.5% |
| 28 | 257 | 13,474,064,514,599 | 44,553,717,901,553 | 97,241,997,209 | 58,125,024,413,361 | 39.5% |
| 30 | 509 | 20,138,103,752,270 | 25,826,642,466,726 | 74,978,678,262 | 46,039,724,897,258 | 52.1% |
| 32 | 509 | 12,055,740,667,917 | 25,826,642,466,726 | 74,978,678,262 | 37,957,361,812,905 | 60.5% |
| 40 | 1,999 | 10,373,803,975,349 | 6,972,584,899,073 | 48,053,777,519 | 17,394,442,651,941 | 81.9% |
| 48 | 4,999 | 5,870,866,326,937 | 2,545,758,021,610 | 36,956,188,914 | 8,453,580,537,461 | 91.2% |
| 56 | 4,999 | 1,072,034,094,027 | 2,545,758,021,610 | 36,956,188,914 | 3,654,748,304,551 | 96.2% |
| 64 | 11,657 | 691,274,970,522 | 1,188,299,527,642 | 26,628,154,202 | 1,906,202,652,366 | 98.0% |
| 72 | 19,997 | 309,732,116,510 | 763,130,962,725 | 21,888,718,226 | 1,094,751,797,461 | 98.8% |
| 80 | 65,521 | 376,271,916,745 | 245,016,236,462 | 14,745,351,519 | 636,033,504,726 | 99.3% |
| 96 | 65,521 | 19,759,077,005 | 245,016,236,462 | 14,745,351,519 | 279,520,664,986 | 99.7% |

It suffices for a negative solution to prove, for **one** row, that every placement of all admissible moduli inside its two cutoffs leaves more than the displayed density. Missing classes can be added freely. We have not proved such a lower bound.

## Proof

First remove every class whose prime divisors are at most $y$. Call the density still missing $U_y$. Then

$$
U\le U_y+\sum_{m>2^b,\ P^+(m)\le y,\ m+1\ \mathrm{prime}}\frac1m ,
$$

where $P^+$ denotes the largest prime divisor. Each sum here involves only distinct moduli. The first term is bounded by the two prime columns, the second by the size column.

### 1. The size column

Consider all even $y$-smooth positive integers $m=2\prod_{p\le y}p^{e_p}$, allowing every exponent at 2. Their total reciprocal mass is $\tfrac12\prod_{p\le y}p/(p-1)$ over primes. Use integer scale $P=2^{84}$ and round this product up at each multiplication. Subtract lower masses of two disjoint sets.

* All $m$ with $\gcd(m+1,105)>1$. At the sizes under consideration $m+1>7$.
* Those with $\gcd(m+1,105)=1$ and index $32+\sum e_p h_p\le32b$, where $2^{h_p}\ge p^{32}$. They satisfy $m\le2^b$.

In both tables start at residue 2 modulo 105 with mass $P/2$. For the first, add the copies of each old cell at residues $rp^e$ with weight divided by $p^e$ for $e\ge1$, stopping at zero. For the second, keep the index as well. In increasing index order add $\lfloor v[i-h_p,r]/p\rfloor$ to $v[i,rp\bmod105]$. The source includes all earlier additions for this prime, so this generates every exponent. Rounding down never increases a deduction. The logarithm bound follows by five squarings of $p\le2^h z/2^{60}$, rounding $z$ up and normalizing. Divide the remaining integer bound by $\lfloor P/10^{15}\rfloor$, rounding up.

### 2. Primes through 20 million

Use [capped redistribution and alignment](NINE.md#loss-at-one-prime) after the initial deletion. Use cap 1 in the alignment through $y$, then $4/3$ through 5000, $3/2$ through 100000 and $5/4$ thereafter, always giving the first rule precedence. Include unused primes as empty steps. Every covering loses all $U_y$.

Use the [divisor average](FIRST.md#separate-a-random-divisor) with the independent exponents of the primes in $[11,q)$ in the rough integer $n$. Write $k=\tau(n)$. At prime $q>y$, a uniform divisor $v$ of $n$ and an independent $j\ge1$ with law $(q-1)/q^j$ give an upper charge

$$
\frac{c_q}{q-1}\,\mathbb E\left[kG\left(vq^j,\frac{(q-1)(c_q-1)}{kc_q}\right)\right].
$$

Here $G(t,u)=\sum_s 4(N(s,t)-u)_+/(35s)$ over all 7-smooth $s$, and $N(s,t)$ counts $d\mid s$ with $2dt+1$ prime. The smooth measure has mass $1/2$ after stripping one factor 2.

Use [the two upper tests](FIRST.md#computing-the-smooth-sum) with smooth cutoff $2\cdot10^9$, 5,842 smooth integers and histogram cap 512. A multiplier $t=vq^j$ can be divisible by 11 and 13. Take the maximum over **all 6,864** residues modulo 15015 coprime to 105. Every $2dt+1$ exceeds 13. For $t\le160000$ the individual trial test can lower the bound. Through 20,000 use the [same table of divisor counts](FIRST.md#tracking-the-rough-factors), now adding all primes starting at 11, including the cap-one steps. Omitted mass keeps the full maximum mean.

Above 20,000 take the minimum of three bounds at each prime.

1. Replace $k$ by $2^{\Omega(n)}$, counting prime factors with multiplicity. The function $k(N-u/k)_+=(kN-u)_+$ is nondecreasing. Replace $G$ by the upper envelope of the residue tests. Convexity permits linear interpolation of the integer upper bounds, and monotonicity permits keeping the value at 512 beyond that point. Call the resulting upper function $g$.
2. Use the quadratic moment from [FIRST.md](FIRST.md#an-unbounded-remainder) with the wider residue set. The initial smooth bound is $10852348016280360/10^{15}$.
3. Use the cubic bound below.

For the first bound the full mean of $2^{\Omega(n)}$ is $\prod_{11\le p<q}(1+c_p/(p-2))$. Start with this upper mean times $g(0)$. For $i=0,\ldots,24$ subtract the lower probability of $\Omega(n)=i$ times $2^i(g(0)-g((q-1)(c_q-1)/(2^ic_q)))$. Apply the prefactor $c_q/(q-1)$. To add a prime $p$, take old probabilities $m_i$ and set
$$
z_0=0,\quad m'_i=(1-c_p/p)m_i+z_i,\qquad
z_{i+1}=(z_i+m_ic_p(p-1)/p)/p.
$$
This is convolution with the geometric exponent law. Round the probabilities down. Products and final charges round up. The initial term pays for every omitted probability.

### 3. Cubic comparison and the infinite range

For $c>1$,
$$
(cx-c+1)_+\le\frac{4c^3}{27(c-1)^2}x^3.
$$
This follows from $(2u-3v)^2(u+3v)\ge0$ with $u=cx$, $v=c-1$. Dropping the prime test entirely bounds the aligned load by the full divisor count divided by $q-1$. Its cubic price is at most
$$
\frac{4c_q^3 C_q}{27(c_q-1)^2(q-1)^3},\qquad
C_q=\frac12\prod_{p<q}\left(1+c_p\frac{7p^2-2p+1}{(p-1)^3}\right)
$$
over primes. The local factor is $\mathbb E(1+V_p)^3$ by summing $(3e^2+3e+1)c_p/p^e$ for $e\ge1$. In [Compact.cpp](Compact.cpp) the increment is evaluated as $c_p(7+12/x+6/x^2)/x$ with $x=p-1$ and intermediate upward rounding.

For the $i$-th prime above 20 million starting at zero put $x=19969970+5i$. The [wheel bound](GAP.md#3-every-prime-beyond-the-cutoff) gives $q-1\ge x$. At cap $5/4$ the charge is at most $125C_q/(27x^3)\le5C_q/x^3$ and the weight grows by a factor at most $1+9/x$. Since
$$
\frac{5}{x^3}+\frac{5(1+9/x)}{(x+5)^2}\le\frac{5}{x^2}\qquad(x\ge2),
$$
the sum over **any finite continuation** costs at most $5C/19969970^2$ for the upper weight $C$ at 20 million. This proves the last prime column. The initial split and the lower bound on the density of 7-smooth holes give the remaining columns.

## Verification

~~~sh
g++ -std=c++17 -O3 -fsanitize=undefined -fno-sanitize-recover=all Compact.cpp -o /tmp/ep273-compact
/tmp/ep273-compact > /tmp/ep273-compact.log
python3 CompactCheck.py < /tmp/ep273-compact.log
python3 density.py
bash check.sh
~~~

[CompactCheck.py](CompactCheck.py) independently computes the cubic tail products with arbitrary-size integers, checks the logarithm inequalities and matches all published rows to [Compact.lean](Compact.lean). [Cubic.lean](Cubic.lean) proves the local inequality and the unbounded comparison for a charge trace. [Compact.lean](Compact.lean) proves the density implication for signed residues given the numerical bounds and trace, and checks the conversion to fractions of smooth holes. Constructing the trace from the aligned moments, the C++ calculations and the smooth search are external to Lean.
