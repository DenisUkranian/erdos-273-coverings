# Erdős #273 · necessary conditions for a covering

[Problem](https://www.erdosproblems.com/273)

## The 7-smooth obstruction

**Theorem 1.** Take finitely many distinct moduli $M=p-1$ with $p$ prime, $p\ge5$, and one arbitrary class per modulus. The 7-smooth moduli alone miss more than $1/300$ of the integers. Hence every covering satisfies

$$
\sum_{M:\ P^+(M)>7}\frac1M>\frac1{300},
$$

where $P^+$ denotes the largest prime factor. The full problem remains open here. [Verification status](STATUS.md).

**Proof.** Add any missing members of $H=\{4,6,10,12,16,18,30,42\}$ with arbitrary residues. Write $x=r+6t$ modulo 5040. One row is lost to 6. In each remaining row let $a,b,c$ indicate parity agreement with the classes for $4,10,16$, and $i,j,k,l$ agreement modulo 6 with those for $12,18,30,42$. A union bound in each coordinate of $t$ modulo $8,3,5,7$ and the Chinese remainder theorem leave at least

$$
f=(8-4a-c-4i)_+(3-j)(5-b-k)(7-l).
$$

Choose the [certificate row](Prices.lean) $(P,Q,U,V,S,T)$ by the three parity matches of $4,10,16$ with the class for 6. For all bits, $2f+Pi+Qj+Uk+Vl$ is at least $S$ on the two rows of its parity and $T$ on the other three. Each penalty occurs at most once. Thus $2\sum f\ge2S+3T-P-Q-U-V\ge3020$.

The reciprocal sum of all even 7-smooth numbers is $\frac12\prod_{p\le7}(1-1/p)^{-1}=35/16$. The [225 distinct exclusions](Table.lean) belong to $H$, are below 4 or have a divisor witnessing compositeness of $M+1$. Their $\lfloor10^7/M\rfloor$ sum to 18,912,571. Subtract the remaining possible mass from the survivors. The uncovered fraction is at least

$$
\frac{1510}{5040}-\frac{35}{16}+\frac{18912571}{10^7}=\frac{2116973}{630000000}>\frac1{300}.
$$

The other classes must cover those survivors. Each contributes at most $1/M$.

## A simultaneous bound for prime divisors

**Theorem 2.** Take any finite irredundant covering of the integers and any nonempty set $S$ of primes dividing its moduli. Let $N(S)$ count the moduli divisible by at least one member of $S$. Then

$$
N(S)\ge 1+\sum_{q\in S}(q-1).
$$

**Proof.** Give each $q$ exactly $q-1$ copies, each adjacent to the moduli divisible by $q$. If the bound fails, take a smallest nonempty set of copies with at most as many neighbors as copies. Each copy has a neighbor. For a set of size $k>1$, any $k-1$ copies have at least $k$ neighbors by minimality. Thus the set has exactly $k$ neighbors, and Hall's theorem matches all of them to distinct copies.

For each represented prime choose a residue avoiding the at most $q-1$ matched residues modulo $q$. Irredundancy gives an integer covered only by a selected neighbor. Change it to the chosen residues, preserving its residues modulo every nonneighbor. This is possible by the Chinese remainder theorem since the selected primes are coprime to the nonneighbors' least common multiple. The resulting integer is uncovered.

[Hall's theorem](Hall.lean), the [matching step](Assign.lean), the [residue changes](Shift.lean) and the [integer conclusion](Reduction.lean) are proved in Lean. The theorem also applies to any irredundant subcover, with $S$ chosen from that subcover.

**Corollary.** If an irredundant cover uses $k$ distinct prime divisors above 103, the number $N$ of moduli with such a divisor satisfies $N\ge178k-503$. Indeed the thirteen primes strictly between 103 and 179 have total deficit $\sum(179-q)=504$. All larger primes contribute at least 178 each. See [linearBound](Fourteen.lean).

## Verification

Run `bash check.sh` with Lean 4.19.0 and its standard library. [The density bound](Seven.lean) uses a common period divisible by $5040\cdot10^7$, with no bound on the exponents or the size of the finite family. [The integer statements](Integers.lean) accept signed residues. All finite inequalities and divisor witnesses are checked in Lean. No external search result is assumed.

## Separate finite computations

[An exhaustive Python proof](SMOOTH.md) gives the exact minimum of 871 missed residues for all 25 admissible divisors of 5040 and the stronger bound $U_7>5/64$. It has no dependency on the profile or large-prime estimates. Run `python3 smooth.py` separately.

[A stronger search](DENSITY.md) proves $U_7\ge12/125$ using two finite trees and the same infinite tail estimate. Run `python3 density.py` with GNU C++17 installed. Neither search is used as a Lean axiom.

## Conditional work

[The conditional reductions](CONDITIONAL.md) convert any lower bound on the number of large prime divisors of an irredundant subcover into a bound on the number of moduli. In particular, fifteen such primes would require at least 2,169 moduli with a prime factor above 103. The script prints the hypotheses. The numerical proof forcing fifteen primes and the profile exclusions remain outside Lean.
