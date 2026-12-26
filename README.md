# Erdős #273 · a necessary condition for a covering

[Problem](https://www.erdosproblems.com/273) · [Краткое доказательство](README.ru.md)

**Partial theorem.** Take finitely many distinct moduli $M=p-1$ with $p$ prime, $p\ge5$, and one arbitrary class per modulus. The 7-smooth moduli alone miss more than $1/300$ of the integers. Hence every covering satisfies

$$
\sum_{M:\ P^+(M)>7}\frac1M>\frac1{300},
$$

where $P^+$ denotes the largest prime factor. The full problem remains open here.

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

**Verification.** Run `bash check.sh` with Lean 4.19.0 and its standard library. [The density bound](Seven.lean) uses a common period divisible by $5040\cdot10^7$, with no bound on the exponents or the size of the finite family. [The integer statements](Integers.lean) accept signed residues. All finite inequalities and divisor witnesses are checked in Lean. No external search result is assumed.
