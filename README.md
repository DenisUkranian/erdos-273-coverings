# Erdős #273 · necessary conditions for a covering

[Problem](https://www.erdosproblems.com/273)

For a finite family of **distinct** moduli $M=p-1$ with $p\ge5$ prime, can one residue class per modulus cover all integers? This project gives necessary conditions. The question remains open here. See the [verification status](STATUS.md).

## A uniform result verified in Lean

**Theorem.** Every such covering needs at least **31 moduli with a prime factor above 7**. The [proof](RECTANGLE.md) restricts several prime coordinates at once. Four small integer certificates suffice. [Lean theorem](ThirtyOne.lean) · [General rectangle bound](BoxPrice.lean).

**Theorem.** Allow an arbitrary additional prime $q>7$ besides $2,3,5,7$. The eligible moduli supported on these five primes miss **more than 1/1000** of the integers for every placement and all exponents. Hence any cover needs at least two different prime divisors above 7. [Short proof](ROTATION.md) · [Signed theorem](TwoPrimes.lean) · [Weighted extension](DISTORTION.md#the-exact-remaining-target).

**Computer-assisted extension.** With any two additional primes above 7, at least [one part in 8,000](TWOAXES.md) remains uncovered. The [product inequality](ProductGap.lean) holds for any finite number of coordinates. The two-prime application uses a separate rational calculation.

## What must already happen below a given size?

**Computer-assisted theorem.** These subfamilies of every proposed cover must already cover the indicated fractions of the integers. Each row imposes both cutoffs at once.

| Modulus at most | Largest prime factor at most | Coverage exceeds |
|---:|---:|---:|
| $2^{32}$ | 509 | 96.20% |
| $2^{48}$ | 4,999 | 99.15% |
| $2^{64}$ | 11,657 | 99.80% |
| $2^{96}$ | 65,521 | 99.97% |

The third row must cover at least **98% of the holes left by all 7-smooth classes**. The [proof and 12 exact bounds](COMPACT.md) use a cubic moment to control the unbounded tail. No profile assumptions enter the calculation.

## A finite necessary test

**Computer-assisted theorem.** Keep only moduli $m\le2^{768}$ whose prime factors are all at most $2^{52}$. In any covering, these classes alone must miss at most $486928/10^{15}$ of the integers. At least [**18,219** of the retained moduli](SPLIT.md) must have a prime factor above 7. The [two tail estimates](FINITE.md) are independent of the number and size of the omitted moduli.

It would suffice to show that every placement of the finite list of admissible retained moduli misses more than this fraction. That lower bound is open here.

## At least 18,219 moduli

**Computer-assisted theorem.** Let $N$ count moduli with a prime factor above 7 in a finite covering. Under capped redistribution, the smooth mass left initially exceeds the loss allowance before charging $N/1250000$ by at least $1457491508913/10^{14}$. Even the two cutoff errors together cost at most $217103380/10^{15}$. Hence $N$ must be at least **18,219**. [The proof](SPLIT.md) pairs four smooth bounds with their own loss estimates. It applies to all profiles. Lean checks the single-coordinate alignment, the two-rate inequality and the final comparisons. The numerical inputs are external.

The [earlier fee calculation](COUNT.md) gives 13,093 and separately implies at least 11,057 moduli with a prime factor above 17 and at least 1,915 with one above 37.

## Thirteen necessary prime divisors

**Computer-assisted theorem.** Every cover must use at least thirteen distinct prime divisors above 7. In increasing order they satisfy

$$
(q_1,\ldots,q_{13})\le(17,31,53,103,167,271,419,719,1693,1693,1693,2777,5261)
$$

coordinatewise. At least **57 distinct moduli** have a prime divisor between 11 and 103, **301** have one between 11 and 1,693, **353** have one between 11 and 2,777 and **411** have one between 11 and 5,261. The [first eight bounds](WINDOWS.md) and [ranks eleven through thirteen](NARROW.md) apply to all profiles. The latter use a sieve for unspecified prime factors and a sifted third moment. These bounds are independent of the historical profile ledger.

## A factor 11, 13 or 17 is necessary

All other classes after the smooth stage can lose at most $0.087943294453860$ of the original mass. Thus the classes whose moduli have a factor 11, 13 or 17 must absorb at least $0.008256705546140$ using the improved density. [The argument](FIRST.md) averages over divisors, then bounds the entire remainder beyond 20 million. [A second calculation](GAP.md) gives an earlier comparison for factors through 29.

## Which profiles suffice?

**Reduction.** A cover would give a cover with all of $4,6,10,12,16,18,30,36,40,60$ present and one of 24 parity patterns. The six digits refer to the first six moduli, with 1 denoting the parity of the class modulo 4 and 2 the other parity.

**Proof.** Add any missing moduli in the list. If 6 has parity 1 and 12 has parity 2, split the class modulo 6 into two classes modulo 12. One lies inside the class modulo 4. Keep the other as the new class modulo 12 and extend the old class modulo 12 to its class modulo 6. Coverage is preserved. The pair of digits for 6 and 12 now has three possibilities. The remaining three free digits give $3\cdot2^3=24$ patterns.

[Profiles.lean](Profiles.lean) proves the reduction starting with signed integer residues. It partitions the 24 patterns into five outside the tracked group, two previously excluded numerically and seventeen pending. The theorem `sufficient` states both outstanding Lean hypotheses explicitly.

[Ordered.lean](Ordered.lean) also proves the simultaneous normalization used by the numerical search. Translate by one if the class modulo 4 is odd, then perform the same exchange for each pair $(m,2m)$ with $m=6,18,30$ as needed. Each operation preserves every previously covered point and changes only its pair of labels. These normalizations preserve existence of a cover. A representative need not retain the original parity pattern.

## A test for every search prefix

**Lemma.** In any finite 7-smooth part, freeze an arbitrary subset of the residues. The other residues can be chosen so that each movable class has a point belonging to no other class of this part. This can be done while retaining every previously covered integer and leaving all other moduli unchanged.

**Proof.** Maximize the union on a common period among choices retaining the original union. A hole exists by Theorem 1. If a movable class has no private point, moving it to that hole strictly enlarges the union. This contradicts maximality. Each private point still works in every subfamily containing its class.

[PrivatePoints.lean](PrivatePoints.lean) proves this for arbitrary finite sets of distinct admissible 7-smooth moduli. In particular, one can freeze the ten classes of a row and prune a branch as soon as any later class has lost all its private points. This is a reduction of the existence question. It does not require every placement to have private points.

## The 7-smooth obstruction

**Theorem 1, verified in Lean.** The 7-smooth classes miss at least $88506643/1764000000>1/20$ of the integers. For the five outer profiles together with 121111 and 121121 the lower bound is $0.097760214$. For 121111 and 121121 it is $0.098962099$, rising to $0.105708130$ for 121111 and $0.18466$ for 111111. Thus any covering satisfies

$$
\sum_{M:\ P^+(M)>7}\frac1M>\frac1{20},
$$

where $P^+$ denotes the largest prime factor.

**Proof.** Pad the smooth family with any missing members of $H=\{4,6,10,12,16,18,30,42\}$ and the twenty-three extra moduli used below. If 12 or 16 has its class inside 4, increase its residue by two. Do the same with 18 if it lies in 6. This retains all covered points and all parities.

Write $x=r+6t$ modulo 5040. One row is lost to 6. On each other row let $a,b,c$ indicate parity agreement with the classes for $4,10,16$, and $i,j,k,l$ agreement modulo 6 with those for $12,18,30,42$. The independent coordinates of $t$ modulo $8,3,5,7$ give at least

$$
f=(8-4a-c-4i)_+(3-j)(5-b-k)(7-l)
$$

survivors of $H$ on this row. Let $A,B,C,D,E$ indicate parity agreement of $4,10,16,12,18$ with 6. Read $(P,Q,U,V,S,T)$ from the [32-row certificate](ProfilePrices.lean). For every compatible choice of bits, $f+Pi+Qj+Uk+Vl$ is at least $S$ on the two rows of the parity of 6 and $T$ on the other three. The indicators $i,j$ can be set only on their assigned sides. Each penalty occurs at most once. Thus $H$ leaves at least $F=2S+3T-P-Q-U-V$ points.

Subtract the full costs of all remaining moduli, with the following [savings](FourSavings.lean) against $H$ when $A=0$. The class for 70 meets 4 or 6 in at least 24 points. If $D=0$, every class for $28,40,112$ meets one of $4,6,12$, saving at least $60,42,15$ points respectively. If $D=1$ and $C=0$, the class for 28 meets one of $4,6,16$ in at least 45 points. In this last case, if $B=0$ as well, 112 meets 6 or 10 in at least 9 points. All counts follow from the least common multiples. These savings are applied to distinct costs.

For [eight more moduli](ExtraSavings.lean) use the full period $R=5040\cdot10^7$ and its multiples. If $A=0$, at least a third of the class for 250 lies in 6 or 4. On the side of 6 the intersection has relative size $1/3$. On the other side the relative size is $1/2$.

* If also $D=0$, the same third is guaranteed for each of $100,256,280,400,448,640,700$. Each is divisible by 4 and coprime to 3. On the side of 4 its class either lies in 4 or meets 12 in one third, since the residues of 4 and 12 are distinct modulo 4.
* If $D=1$ and $C=0$, use a quarter for 100 and 700. Both have greatest common divisor 4 with 16. The same argument uses 16 in place of 12.

The extra savings in units of $1/R$ are 0 when $A=1$, then 490575000, 211200000 or 67200000 in the respective cases when $A=0$. Let $J$ be $F$ plus the first four savings, scaled by $10^7$, plus these extra savings. [The first comparison](ExtraSavings.lean) gives $J\ge16591200000$. The seven specified profiles give at least 19620000000, the pair gives at least 19680575000 and 121111 gives at least 20020575000.

**A disjoint pair.** For $A=0,D=1$ replace the savings for $28,40,70,112$ by the following six terms in units of $1/5040$. These [amounts](Smooth22.lean) replace all previous charges for the same moduli.

| Modulus | Guaranteed saving |
|---:|---|
| 28 | 0 if $C=1$, otherwise 72 if $B=0,E=1$ and 45 in the other cases |
| 40 | 0 |
| 70 | 32 if $E=1$, otherwise 24 |
| 112 | 9 if $B=0$, otherwise 0 |
| 36 | 28 if $B=1,C=0$, otherwise 0 |
| 126 | 8 if $B=1$, otherwise 0 |

When $E=1$ the classes for 6 and 18 are [disjoint](Disjoint.lean) on the same side. A class for 28 or 70 on that side intersects them in fractions $1/3$ and $1/9$ of itself. On the opposite side 70 loses half to 4. For the 72-point bound on 28, either its class lies in 4 or it agrees with 16 modulo four. In the latter case five terms in twenty lie in 16 and four in 10. Exactly one lies in both, by coprimality of the index periods 4 and 5. This gives $180(5+4-1)/20=72$.

When $B=1$, both 36 and 126 meet 10 in one fifth on the side of 6. On the opposite side 126 loses half to 4, while for $C=0$ the class for 36 either lies in 4 or loses a quarter to 16. When $B=C=0$, each of 256 and 448 meets 6 or 10 in at least a fifth. This [raises the extra savings](OneIn24.lean) from 211200000 to 273075000.

Use the original score outside $A=0,D=1$. Write $J'$ for the resulting score. [Checking all 32 choices](Smooth22.lean) gives $J'\ge17000575000$.

**Three projections modulo six.** Set $W=945\cdot5040=4762800$. Write $U=1$ if every residue modulo 6 of the parity of the class for 6 agrees modulo 6 with a class for 6, 12 or 30. Otherwise set $U=0$.

For $A=B=C=0$, $D=E=1$, $U=0$, increase $F$ by 12. Indeed an unoccupied row has $i=k=0$ and its [row bound](RowSlack.lean) satisfies
$$
8(3-j)5(7-l)+140j+60l\ge680=668+12.
$$
The other rows keep their original bounds. Call this increment $s$, taking $s=0$ in all other cases.

Use the following further savings only when $A=0$. They concern nine distinct moduli outside the previous list. A class for $m$ meeting a class for $n$ loses at least $\gcd(m,n)/n$ of its cost. The [formal proof](SideCosts.lean) counts a progression of this size in the intersection.

| Moduli | Condition | Saving in units of $1/W$ |
|---|---|---:|
| 490 | Always | 3240 |
| 196 | $C=0$ | 6075 |
| 196 | $C=1,B=0$ | 4860 |
| 108 | $C=0,B=1$ | 8820 |
| 150, 210 | $C=1$ | 6804 together |
| 162, 378, 486, 882 | $B=1$ or $U=1$ | 11440 together |

For 490 the witness is 6 or 4. For 196 with $C=0$ use 6, 4 or 16, and with $C=1,B=0$ use 6 or 10. For 108 use 10, 4 or 16. For 150 and 210 use 4 or 16. In the last row each class meets 4 on its side. On the other side it meets 10 if $B=1$. If $U=1$, it meets 6, 12 or 30 because its modulus is divisible by 6. In all cases the saved fraction is at least one fifth.

Write $G$ for the sum of the applicable entries. [Checking all 64 bit patterns](Smooth20.lean) gives
$$
J''=945(J'+10^7s)+10^7G\ge16274455875000.
$$
The sum of reciprocals of all even 7-smooth numbers is $35/16$. The [600 exclusions](Table.lean) belong to $H$, are below 4 or have a divisor witnessing compositeness of $M+1$. Their $\lfloor10^7/M\rfloor$ sum to 18,959,745. Thus
$$
U_7\ge\frac{J''}{945R}-\frac{35}{16}+\frac{18959745}{10^7}
\ge\frac{88506643}{1764000000}>\frac1{20}.
$$

Each additional class covers at most $1/M$ of the integers. [Cover20.lean](Cover20.lean) constructs a common period for any such signed integer cover, proves the reciprocal inequality and applies the bound to the loss comparison. The stronger special case 111111 follows already from [the first four savings](ProfileDensity.lean).

## A simultaneous bound for prime powers

**Theorem 2, verified in Lean.** Let $S$ be any nonempty set of distinct prime powers dividing the moduli of a finite irredundant covering. Let $N(S)$ count the moduli divisible by some member of $S$, each counted once. Then

$$
N(S)\ge 1+\sum_{p^e\in S}(p-1).
$$

In particular, if $p^{k+n}$ occurs as a divisor and $n\ge1$, at least $1+n(p-1)$ moduli are divisible by $p^{k+1}$. Take the powers with exponents $k+1,\ldots,k+n$.

**Proof.** Give each $d=p^e$ exactly $p-1$ copies, adjacent to the multiples of $d$. If the bound fails, take a smallest nonempty set of copies with at most as many neighbors as copies. A singleton has a neighbor. For a set of size $k>1$, any $k-1$ copies have at least $k$ neighbors by minimality. Thus the set has exactly $k$ neighbors, and [Hall's theorem](Hall.lean) matches all of them to distinct copies.

Start with a point covered only by a selected neighbor. Process the represented powers in increasing order. At $d=p^e$, take $L$ to be the least common multiple of the nonneighbor moduli and all previously processed powers. None is divisible by $d$, so $d$ does not divide $L$. The points $x+iL$ for $0\le i<p$ are distinct modulo $d$. Choose one avoiding the at most $p-1$ residues of the moduli matched to copies of $d$. This preserves all earlier choices and avoids the nonneighbors. The resulting integer is uncovered.

[PrimePowers.lean](PrimePowers.lean) proves the local bound and the exponent interval corollary for signed residues. The code constructs a suitable common multiple directly. The original [prime-only argument](Reduction.lean) is its special case.

**Corollary.** If an irredundant cover uses $k$ distinct prime divisors above 103, the number $N$ of moduli with such a divisor satisfies $N\ge178k-503$. Indeed the thirteen primes strictly between 103 and 179 have total deficit $\sum(179-q)=504$. All larger primes contribute at least 178 each. See [linearBound](Fourteen.lean).

## Losses on the remaining classes

[The distortion argument](DISTORTION.md) proves an exact mass identity, a quadratic loss estimate and a bound on the mass of any residue class. Only steps that enlarge the visible modulus contribute distortion factors. Expanding the square gives [a global upper bound](Budget.lean) depending only on the moduli and refinement schedule, valid for any finite number of steps. The resulting bound is too large to resolve the question.

## Verification

Run `bash check.sh` with Lean 4.19.0 and its standard library. [The density bound](Smooth20.lean) uses a common period divisible by $4762800\cdot10^7$, with no bound on the exponents or the size of the finite family. [The integer statements](Integers.lean) accept signed residues. The formal density proof checks its own inequalities and divisor witnesses without external search results.

## Separate finite computations

[An exhaustive Python proof](SMOOTH.md) gives the exact minimum of 871 missed residues for all 25 admissible divisors of 5040 and the stronger bound $U_7>5/64$. It has no dependency on the profile or large-prime estimates. Run `python3 smooth.py` separately.

[A stronger search](DENSITY.md) proves $U_7\ge481/5000$ using 13,700 finite trees and the same infinite tail estimate. Run `python3 density.py` with GNU C++17 installed. Neither search is used as a Lean axiom.

## Conditional work

[The conditional reductions](CONDITIONAL.md) convert any lower bound on the number of large prime divisors of an irredundant subcover into a bound on the number of moduli. The latest conditional bound is **16 primes and 2,359 moduli** with a prime factor above 103. The script prints the comparison hypotheses. The numerical inputs that force sixteen primes and the profile exclusions remain outside Lean.
