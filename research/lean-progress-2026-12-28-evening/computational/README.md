# Five-slot deficit: certified numerical necessary conditions

## Setting

Suppose a finite family of residue classes with pairwise distinct moduli (m=p-1), where (pgeq5) is prime, covers all integers. Write each modulus as (m=su), where (s) is its largest 29-smooth divisor. Fix a surviving inner point (its coordinates at primes up to 29 avoid the classes with (u=1)). Keep the outer pairs ((u,amod u)) with compatible inner residues, merging identical pairs. Treat pure prime-power restrictions separately.

Each mixed outer pair can be assigned to a mixed divisor (vmid u), projecting its residue to (v). Every mixed divisor has (k) slots. A finite bipartite matching computes the minimum number (D_k) of unassigned pairs. On a surviving inner point, a covering outer system must contain a covering connected component of outer prime coordinates: if every component had an avoiding assignment, combining those assignments would avoid every outer restriction. The estimates below apply to each covering component.

## Verified ledger consequences

The preceding inner-measure computation gives a common mass
[
 M=22775667648587/10^{15}=0.022775667648587,
 qquad C=256547291/8294400.
]
Here (C) bounds the density of the inner submeasure with respect to ordinary uniform measure. Twelve of the 80 coupled rows have improved mass estimates, giving the increased minimum (22801183285531/10^{15}). For compatibility with the existing tail estimates the common mass remains (M).

In the adaptive product model the simultaneous integrated outer-price envelope for (k) slots has the upper bound (M-G_k). The following ledger is in integer units of (10^{-15}).

| k | Coupled prefix cost to 251 | Remaining cost incl. tail | G_k |
|---:|---:|---:|---:|
| 4 | 19256156916358 | 1291614626321 | 2227896105908 |
| 5 | 20455446808499 | 2124573222234 | 195647617854 |
| 6 | 22274621125620 | 3452545153583 | -2951498630616 |

The bound on the product-price of an arbitrary single mixed outer pair is
[
 w=rac{6239160}{1758267269}.
]
For the nonnegative envelope (A(k;x)), a covering component requires (1le A(k;x)+D_k w). On the other hand, (int A(k;x),dmu(x)le M-G_k). For (0le t<G_k/M), the ordinary density of surviving points with (A(k;x)<1-t) is at least
[
 rac{G_k-Mt}{C(1-t)}.
]
Consequently:
- (D_5geq3) on a guaranteed set of ordinary density at least (1107433837/10^{15}).
- (D_4geq28) on a possibly different set of ordinary density at least (1637253979/10^{15}).
- A fractional capacity of 5.062 has a strict positive integrated margin (524550448/10^{15}).

In particular some mixed outer modulus must have at least six distinct active residues on the first set: otherwise each pair could be assigned to its own modulus with capacity five.

## High-rank conditional constraints

Retaining the same product upper caps and the common mass, the chosen (t=0.00858) gives a surviving set of density at least (7578377/10^{15}). On this set the following conditions hold simultaneously for any covering component. If (D_5le h), each allocation leaving at most (h) pairs unassigned needs at least the indicated number of occupied slots whose original moduli have at least the specified number of distinct prime factors between 31 and 65,536.

| h | Minimum number of such prime factors | Minimum occupied slots / original moduli | Minimum distinct projection divisors |
|---:|---:|---:|---:|
| 3 | 7 | 1690358858133137 | 338071771626628 |
| 4 | 7 | 4043322577509 | 808664515502 |
| 5 | 6 | 153145066240 | 30629013248 |
| 6 | 6 | 15777328263 | 3155465653 |
| 7 | 6 | 2731340851 | 546268171 |
| 10 | 5 | 68862249 | 13772450 |
| 15 | 5 | 3338220 | 667644 |
| 20 | 4 | 99743 | 19949 |
| 25 | 4 | 3154 | 631 |

These counts are conditional on the stated upper bounds on (D_5). The density sets for different results must not be added. The negative six-slot margin in the price table is important: this calculation does not rule out arbitrary multiplicity.

The explicit noncover checked by `dense.py` uses 11,358 eligible classes; it has (D_5=6622) on a designated inner point, but the all-zero outer tuple avoids all mixed restrictions. Thus a large Hall deficit by itself neither implies coverage nor proves impossibility.

## Replay and scope

`sh replay.sh` reproduces the four stored quick-check logs exactly and verifies the ten unresolved mask keys against the registry. It uses Python 3.10+ with assertions enabled. The intermediate `multi.log` is intentionally reduced to its 232 exact `q` header records (prime and cap); the two quick checkers only read those columns. No numerical values in the used columns were changed. The original `fast.log`, `extra.log` and `ten.log` input ledgers and all four checked output logs are included unchanged. The upstream computation of the 80-row inner submeasures, coupled prefix costs, outer suffix and infinite tail is not repeated by this compact replay.

This package certifies the arithmetic consequences of those earlier ledgers; it is not an end-to-end proof or an end-to-end Lean formalization of the numerical pipeline.
