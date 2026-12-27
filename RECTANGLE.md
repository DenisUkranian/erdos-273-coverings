# A rectangle of allowed residues

**Theorem.** Every covering of the integers by one class per distinct modulus $m=p-1$, with $p$ prime and at least 5, uses at least **31** moduli having a prime divisor greater than 7. [ThirtyOne.lean](ThirtyOne.lean) proves this for arbitrary signed residues and unbounded exponents. It uses no external numerical input.

## Proof

Pass to an irredundant subcover. Suppose at most 30 moduli have a prime divisor above 7. There are at least two such primes by the [one-prime obstruction](ROTATION.md). By [incidence](Incidence.lean) the sum of $q-1$ over these primes is less than 30. Three primes cost at least $10+12+16=38$, so the support above 7 is one of $(11,13),(11,17),(11,19),(13,17)$. Let $U$ be the density missed by the smooth classes. By [the smooth theorem](Smooth20.lean), $10^6 U\ge50170$.

For each prime $q$ in any set $S$ of distinct primes above 7, keep a subset of $w_q$ residues. The intersection of these restrictions with the smooth holes has density exactly $U\prod w_q/q$. Within the rectangle a class modulo $m$ has density in the original period at most
$$
\frac1m\prod_{q\in S,\ q\nmid m}\frac{w_q}{q}.
$$
Both facts follow by shifting through all residues of a new prime while fixing the earlier coordinates. [Slices.lean](Slices.lean) and [Rectangle.lean](Rectangle.lean) implement the shift and induction. [BoxPrice.lean](BoxPrice.lean) sums the resulting costs.

For the pair $q,r$ discard every residue occupied modulo $q$ by a present label in $A$, and similarly modulo $r$ for $B$. Let $i,j$ be the numbers of distinct discarded residues. The lists are disjoint and the remaining labels number at most $30-i-j$. The table gives the lists and the integer fee $k$.

| $q,r$ | $A$ | $B$ | $k$ | Cutoff | Minimum gap |
|---|---|---|---:|---:|---:|
| 11, 13 | 22, 66, 88, 198 | 52, 78, 130, 156, 312 | 66000 | 2166 | 11561 |
| 11, 17 | 22, 66, 88, 198 | 102, 136, 238, 306, 408, 612, 918 | 75000 | 2493 | 623162 |
| 11, 19 | 22, 66, 88, 198 | 190, 228, 418, 456, 570 | 66000 | 3166 | 1126305 |
| 13, 17 | 52, 78, 130, 156, 312 | 102, 136, 238, 306, 408, 442 | 76000 | 2907 | 1623454 |

Put $f(q,i,m)=q$ if $q\mid m$ and $q-i$ otherwise. In units of $1/(10^6qr)$ each remaining class costs at most
$$
c_m=\left\lceil 10^6 f(q,i,m) f(r,j,m)/m\right\rceil.
$$
Only multiples of $q$ or $r$ through $\lfloor10^6qr/k\rfloor$ can have positive excess over $k$. Scan these multiples, omitting $A\cup B$, composite successors and labels with a third prime factor above 7. Let $P$ be the retained list, with each label included once. For every $0\le i\le |A|$ and $0\le j\le |B|$ the integer gap
$$
50170(q-i)(r-j)-(30-i-j)k-\sum_{m\in P}(c_m-k)_+
$$
is positive. Thus the remaining labels cannot cover the rectangle of smooth holes. This proves the theorem.

[PairPlan.lean](PairPlan.lean) and [PairData.lean](PairData.lean) check the four scans and all 142 strict comparisons in the kernel. [Restricted.lean](Restricted.lean) and [PairBound.lean](PairBound.lean) apply them even if labels are missing or several forbid the same residue. To reproduce the proof run `bash check.sh` using Lean 4.19.0.
