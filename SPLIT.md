# At least 18,219 moduli

**Computer-assisted theorem.** Suppose one residue class per distinct modulus $p-1$, with $p$ prime and at least 5, covers the integers. At least **18,219** of the moduli have a prime factor above 7. This many are necessary even when counting only moduli at most $2^{768}$ whose prime factors are at most $2^{52}$. The other moduli are unrestricted. No profile ledger enters the proof.

## Joint comparison

Write $N$ for the count with both cutoffs. Use the [finite split](FINITE.md) with its counting caps and the [fee calculation](COUNT.md) with one fee $1/1250000$ per label. Normalize only the smooth part as in [the density proof](DENSITY.md). Each of the 13,700 roots has a pair $(u,v)$ from this table. The smooth part misses at least $u/10^6$ and the counted labels cost at most $v/10^{14}+N/1250000$ in the loss comparison.

| Roots | $u$ | $v$ |
|---:|---:|---:|
| 1 | 96200 | 8162508491087 |
| 9 | 97000 | 8229039899939 |
| 10 | 98400 | 8336129161183 |
| 13680 | 100000 | 8454954801466 |

The [density calculation](DENSITY.md) supplies the first two thresholds. The same depth-26 algorithm, with 6,000 vertices allowed per root, certifies 13,690 roots at 0.0984 and 13,680 at 0.1. The successful searches have 55,804 and 59,020 vertices respectively. Failures are passed to the weaker thresholds. The exceptional root for 0.0962 is 5512. The corresponding fee calculation is described below.

The omitted sizes and primes cost at most $(33834621+183268759)/10^{15}$ in the same redistribution schedule, by the two products in [the finite argument](FINITE.md). In each row,
$$
10^8u-v\ge1457491508913 .
$$
At $N=18218$ the remaining margin in units of $10^{-15}$ is
$$
10\cdot1457491508913-800000000\cdot18218-33834621-183268759=297985750>0.
$$
A cover must lose its entire initial mass, giving the contradiction.

## Keeping the initial mask

At a prime $q$ align all earlier rough prime coordinates using the conditional caps as in [the earlier comparison](NINE.md). The mass initially on the smooth coordinates is bounded by the uniform measure restricted to the roots missed by the ten initial classes. Regard those roots as a set $A$ of digit tuples for
$$
(x\bmod 2,\lfloor x/2\rfloor\bmod 2,\lfloor x/4\rfloor\bmod 2,
 \lfloor x/8\rfloor\bmod 2,x\bmod3,\lfloor x/3\rfloor\bmod3,x\bmod5).
$$
Each cylinder fixes or ignores each digit. On every line in one digit, move the live cells to the first positions and each fixed digit of a hit to zero. For fixed values of the other coordinates this can only increase the sum of the positive parts over live cells. Indeed, restrict the weights to those cells, take their count as the new total, and apply the [alignment inequality](MaskCredit.lean). Unrestricted hits remain constant on the line. A hit requiring one digit contributes in at most the first cell. This argument also permits higher digits, on which $A$ has no restriction.

Use digit orders $(6,5,4,3,2,1,0)$ and $(3,2,1,5,4,6,0)$ and keep the smaller total upper estimate. All labels require the first binary digit, which is now zero. On this half write $x=2t$. For each $g\mid360$, compute the fraction of residues $t\bmod360$ with $\gcd(t,360)=g$ for which $2t$ is **absent** from the compressed set. All denominators divide 96. Given the aligned valuation state $n$ after stripping the mandatory factor 2, the other digits in this cell are uniform over precisely that bucket with $g=\gcd(n,360)$. The aligned loads depend only on $n$. Thus one may multiply their positive-part costs by the complementary fraction $\ell_n$. On the unenumerated tail keep the original quadratic cost. The improvement is used only at primes through 37 on the twenty exceptional roots.

## Two rates at one atom

Keep the notation $a_d,B,T,X$ and the moment and deletion tests of [COUNT.md](COUNT.md). In a round the active set is $I$. For an arbitrary subset $J$ we need to dominate the cost of its load by a linear sum of group charges. Treat a single atom first. Its cost before the common factor is
$$
 f(z)=\ell_n(z-T)_+\quad(n\le Y),\qquad f(z)=z^2/(4T)\quad(n>Y).
$$
Set $\ell_n=1$ when no mask is used. The original common rate $f(X)/X$ is valid by convexity. Put the groups whose current charges exceed the fee into $P$. Let $x$ be the full load of $P$ and $y=X-x$. Give $P$ rate $f(x)/x$ and its complement rate $(f(x+y)-f(x))/y$. A group of zero load needs no rate.

**Proof.** If the chosen loads are $s\le x$ and $t\le y$, convexity bounds $f(s)$ by $sf(x)/x$. The increment $f(s+t)-f(s)$ is at most $f(x+t)-f(x)$, which by convexity is at most $t(f(x+y)-f(x))/y$. Summing the two inequalities and then summing over atoms proves the bound for all subsets. Every convex mixture with the previous charge vector remains valid. Subtracting the fee and summing the positive parts bounds the excess. Marginal deletions continue to use the original derivative argument with the mask multiplier on exact atoms.

## Integer implementation

[SplitFee.cpp](SplitFee.cpp) first carries out the common-rate rounds. The exact-atom deductions from the mixed moments for the common rate and marginal increase respectively by
$$
 (1-\ell_n)4T(X-T)/X,\qquad (1-\ell_n)2T
$$
when $X>T$. In the final active set through 73 it also tries up to four two-rate rounds. For quadratic rates the two numerators with denominator $4T$ are $x$ and $X+x$. Use the same moment transform on $P$ alone and on $I$ to compute their expectations. On exact atoms subtract
$$
x-4T\ell_n(x-T)_+/x,\qquad
X+x-4T\ell_n\big((X-T)_+-(x-T)_+\big)/y
$$
from the respective numerators. Ignore an expression when its denominator is zero, since that part has no active hit there. Negative deductions use the upper atom bound. Other deductions use the lower atom bound. Divide and round down for deductions and up for charges. Test mixtures with new fraction $1/128,1/64,\ldots,1$, rounding each group upward. Every tested mixture is a valid bound independently of the choices in subsequent rounds.

The unrestricted bill through 37 is 8060723751804 in units of $10^{-14}$. Its part above 37 is 394231049662. The latter is used for every root. Neither the mask nor the two rates affect the analytic bound above 10000. Changing caps above 16384 in the finite argument is justified exactly as in [the original cutoff comparison](FINITE.md#concluding-the-two-assertions).

## Reproduction

~~~sh
python3 density.py
python3 SplitCheck.py
python3 Finite.py
python3 FiniteCheck.py
bash check.sh
~~~

[MaskCredit.lean](MaskCredit.lean) proves the masked one-coordinate inequality. [Split.lean](Split.lean) proves the two-rate bound, mixtures and deduction of fees for arbitrary finite mixtures of atoms after scaling to integers. [Bill.lean](Bill.lean) checks the joint comparison, including a signed covering implication and the version with both cutoffs. The passage from the actual normalized system to the numerical estimates, the enumeration, the moment calculations and the inputs to the two tail bounds remain external to Lean.
