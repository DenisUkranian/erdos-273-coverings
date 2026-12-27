# Erdős #273 · necessary conditions for a covering

[Problem](https://www.erdosproblems.com/273)

For a finite family of **distinct** moduli $M=p-1$ with $p\ge5$ prime, can one residue class per modulus cover all integers? This project gives necessary conditions. The question remains open here. See the [verification status](STATUS.md).

## Three necessary prime divisors

**Computer-assisted theorem.** Every cover must use at least three distinct prime divisors above 7. In increasing order the first three satisfy $p_1\le29$, $p_2\le67$ and $p_3\le271$. At least **39 moduli** must have a prime factor between 11 and 271. See [the proof and checks](RANKS.md). This uses a single argument for every parity pattern.

## How much must the first six primes above 7 contribute?

The classes with a prime divisor in $\{11,13,17,19,23,29\}$ must contribute a weighted reciprocal sum of at least $274766023409/10^{14}$. The other classes after the 7-smooth stage can lose at most $0.09325233976591$ of the original mass, below the computed $0.096$ that survives this stage. [The short proof and reproduction commands](GAP.md) use no data from the profile ledger. Lean verifies the general distortion estimates, the unbounded final comparison and the conditional subtraction. The finite computations and Euler product reduction are external.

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

**Theorem 1.** The 7-smooth classes miss more than $1/50$ of the integers. Hence every covering satisfies

$$
\sum_{M:\ P^+(M)>7}\frac1M>\frac1{50},
$$

where $P^+$ denotes the largest prime factor.

**Proof.** Add missing members of $H=\{4,6,10,12,16,18,30,42\}$ and the moduli 28 and 70. Write $x=r+6t$ modulo 5040. One row is lost to 6. On each other row let $a,b,c$ indicate parity agreement with the classes for $4,10,16$, and $i,j,k,l$ agreement modulo 6 with those for $12,18,30,42$. Counting the available values of $t$ in the independent coordinates modulo $8,3,5,7$ leaves at least

$$
f=(8-4a-c-4i)_+(3-j)(5-b-k)(7-l)
$$

survivors. Select the [certificate](Prices.lean) $(P,Q,U,V,S,T)$ by the parity agreements of $4,10,16,12$ with 6. For all compatible bits, $2f+Pi+Qj+Uk+Vl$ is at least $S$ on the two rows of the parity of 6 and $T$ on the other three. Each penalty occurs at most once. Thus the number of survivors is at least $(2S+3T-P-Q-U-V)/2$.

This gives 1577 if 4 and 6 agree in parity. Otherwise it gives 1553 if 6 and 12 agree, and 1510 in the remaining case. When 4 and 6 differ, the class modulo 70 meets one of them in at least 24 points. In the 1510 case, if the class modulo 12 lies inside the class modulo 4, move it inside the class modulo 6 and use 1553. Otherwise 4 and 12 occupy different residues modulo 4 of the same parity, so the class modulo 28 meets one of 4, 6 or 12 in at least 60 points. Thus after allowing for [forced intersections](Overlap.lean), in every case we may start at 1577 and subtract the full costs of 28 and 70.

The reciprocal sum over all even 7-smooth numbers is $35/16$. The [400 exclusions](Table.lean) belong to $H$, are below 4 or have a divisor witnessing compositeness of $M+1$. Their $\lfloor10^7/M\rfloor$ sum to 18,950,785. Subtracting the remaining possible mass leaves at least

$$
\frac{1577}{5040}-\frac{35}{16}+\frac{18950785}{10^7}=\frac{2579891}{126000000}>\frac1{50}.
$$

Each additional class can cover at most $1/M$ of the integers.

## A simultaneous bound for prime divisors

**Theorem 2.** Take any finite irredundant covering of the integers and any nonempty set $S$ of primes dividing its moduli. Let $N(S)$ count the moduli divisible by at least one member of $S$. Then

$$
N(S)\ge 1+\sum_{q\in S}(q-1).
$$

**Proof.** Give each $q$ exactly $q-1$ copies, each adjacent to the moduli divisible by $q$. If the bound fails, take a smallest nonempty set of copies with at most as many neighbors as copies. Each copy has a neighbor. For a set of size $k>1$, any $k-1$ copies have at least $k$ neighbors by minimality. Thus the set has exactly $k$ neighbors, and Hall's theorem matches all of them to distinct copies.

For each represented prime choose a residue avoiding the at most $q-1$ matched residues modulo $q$. Irredundancy gives an integer covered only by a selected neighbor. Change it to the chosen residues, preserving its residues modulo every nonneighbor. This is possible by the Chinese remainder theorem since the selected primes are coprime to the nonneighbors' least common multiple. The resulting integer is uncovered.

[Hall's theorem](Hall.lean), the [matching step](Assign.lean), the [residue changes](Shift.lean) and the [integer conclusion](Reduction.lean) are proved in Lean. The theorem also applies to any irredundant subcover, with $S$ chosen from that subcover.

**Corollary.** If an irredundant cover uses $k$ distinct prime divisors above 103, the number $N$ of moduli with such a divisor satisfies $N\ge178k-503$. Indeed the thirteen primes strictly between 103 and 179 have total deficit $\sum(179-q)=504$. All larger primes contribute at least 178 each. See [linearBound](Fourteen.lean).

## Losses on the remaining classes

[The distortion argument](DISTORTION.md) proves an exact mass identity, a quadratic loss estimate and a bound on the mass of any residue class. Only steps that enlarge the visible modulus contribute distortion factors. Expanding the square gives [a global upper bound](Budget.lean) depending only on the moduli and refinement schedule, valid for any finite number of steps. The resulting bound is too large to resolve the question.

## Verification

Run `bash check.sh` with Lean 4.19.0 and its standard library. [The density bound](Seven.lean) uses a common period divisible by $5040\cdot10^7$, with no bound on the exponents or the size of the finite family. [The integer statements](Integers.lean) accept signed residues. All finite inequalities and divisor witnesses are checked in Lean. No external search result is assumed.

## Separate finite computations

[An exhaustive Python proof](SMOOTH.md) gives the exact minimum of 871 missed residues for all 25 admissible divisors of 5040 and the stronger bound $U_7>5/64$. It has no dependency on the profile or large-prime estimates. Run `python3 smooth.py` separately.

[A stronger search](DENSITY.md) proves $U_7\ge12/125$ using two finite trees and the same infinite tail estimate. Run `python3 density.py` with GNU C++17 installed. Neither search is used as a Lean axiom.

## Conditional work

[The conditional reductions](CONDITIONAL.md) convert any lower bound on the number of large prime divisors of an irredundant subcover into a bound on the number of moduli. The latest conditional bound is **16 primes and 2,359 moduli** with a prime factor above 103. The script prints the comparison hypotheses. The numerical inputs that force sixteen primes and the profile exclusions remain outside Lean.
