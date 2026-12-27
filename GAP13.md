# Thirteen selected smooth moduli outside the divisors of 5040

This page records a conditional implication for the 2,988-row supplement. Its input estimates concern a normalized representative of a hypothetical cover. In particular the number 13 here counts selected moduli, not distinct prime factors.

Let $E$ be the set of selected 7-smooth moduli which do not divide 5040. For $F\subseteq E$ let $R(F)$ be the density covered by the classes in $F$ and by no other selected 7-smooth class.

## External inputs

The supplement reports the following conclusions, assuming the earlier normalization, loss comparison and tree calculations.

* Each open row requires $|E|\ge13$. In increasing order its members at ranks 10 through 13 are at most 24,696, 44,100, 121,500 and 163,840 respectively.
* For $J\subseteq E$ with $|J|\le12$, one has $10^{12}R(E\setminus J)>341949738$.
* For 2,944 rows the reported minimum is already at least 14. In the remaining 44 rows, if $|E|=13$, the [initial list](exact13.tsv) contains 244 pairs of row and possible mask. The low to high bits stand for 96, 100, 108, 150, 162 and 192. The first bit is set and at least three of the other five bits are set in each remaining mask.
* If $|E|=13$, the reported bounds on ranks 10 through 13 are 2,016, 2,592, 2,800 and 2,916. Feasibility of a surviving mask is unknown.

For the 3,000-row input, [Turn.lean](Turn.lean) checks the comparison giving upper bounds 0.159323513944 above 7 and 0.040506705566 from 107 onwards. The second amount is included in the first. The 2,988-row input adds credits of $(4542371586192+482337125552)/2^{55}$. The second numerator already includes the Turn107 improvement. The resulting upper bounds before the geometric adjustment are 0.159184050262 and 0.040367241883. [Gap13.lean](Gap13.lean) checks the rational arithmetic. The validity and disjointness of the credited amounts are external.

## Formal implications

Suppose $|E|=13$. For any $m\in E$ take $J=E\setminus\{m\}$. Then $R(\{m\})\le 1/m$, so $341949738m<10^{12}$. This gives $m\le2924$. For $2917\le m\le2924$ a proper divisor of $m+1$ is, in order, $2,3,2,23,2,37,2,3$. Thus $m\le2916$ without another smoothness test.

If a different selected smooth class modulo $n$ meets the one modulo $m$, it removes $1/\operatorname{lcm}(m,n)$ from the available density. At $m=2916$ the quantity $\operatorname{lcm}(m,n)/m$ must exceed 347. This forbids every $n\le347$ and every divisor of 5040, since $5040/\gcd(5040,2916)=140$. At $m=2800$ the ratio must exceed 23, which also forbids every divisor of 5040. These statements are proved in [Gap13.lean](Gap13.lean) from the exclusive density hypothesis.

## Overlaps after projection

Fix the current period $Q$. For class $i$ put $g_i=\gcd(Q,m_i)$. Over each live cell modulo $Q$ in its projected phase, the fraction hit is exactly $g_i/m_i$. For two labels put $G=\operatorname{lcm}(g_i,g_j)$ and $M=\operatorname{lcm}(m_i,m_j)$. When $\gcd(m_i,m_j)=\gcd(g_i,g_j)$ and $G=\gcd(Q,M)$, every cell in the intersection of the projected phases has simultaneous hit fraction $G/M$. Indeed the first equality gives compatibility of the original phases. The second gives compatibility with the cell. [Lifting.lean](Lifting.lean) proves both exact counts by an injection on a single orbit and repetition over the enlarged period.

Take any collection of edges in which each label has at most one smaller parent. Each selected intersection may be subtracted in full from the sum of the selected hit weights. At a point with $k>0$ hits, the smallest label hitting it contributes no edge, leaving at most $k-1$ deductions. [Forest.lean](Forest.lean) proves this for arbitrary nonnegative integer weights. It also allows the union of any number of earlier hits to be deducted once per label. Rational weights follow by clearing denominators.
