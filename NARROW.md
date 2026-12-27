# Prime ranks with a separate tail bound on each branch

**Computer-assisted theorem.** In a cover by distinct admissible moduli, write $q_1<q_2<\cdots$ for their prime divisors above 7. Then
$$
q_{11}\le1693,\qquad q_{12}\le2777,\qquad q_{13}\le5261.
$$
At least 301, 353 and 411 moduli respectively have a prime divisor above 7 within these cutoffs. The proof works for all profiles, with arbitrary exponents and any finite number of moduli.

## Proof

For each $(K,H)$ in the table suppose at most $K$ primes in $(7,H]$ occur. Pad to $K$ with empty steps and use the [early prices](TWELVE.md) and the first $K$ caps from [the twelve-position calculation](THIRTEEN.md). Each branch specifies all present primes up to some cut. Write $v$ for its original price in units of $10^{-15}$ before any credit. Use two consequences of the specified prefix.

1. Append successive primes strictly beyond the cut to complete this prefix to length $K$. Write the resulting list as $r_i$. Each $r_i$ is at most the actual prime in position $i$. By monotonicity the third moment just before the tail is bounded by
$$
M=\left\lceil317\prod_{i=1}^K\left(1+c_i\frac{7r_i^2-2r_i+1}{(r_i-1)^3}\right)\right\rceil.
$$
2. For each of the first eight positions **within the specified prefix**, compute the [unused early price](THIRTEEN.md#credit-for-the-first-four-primes). Use the largest credit among the eight digit orders in [Narrow.py](Narrow.py), rounding down at scale $10^{12}$ per position. Each order bounds the same loss for that one position, so orders may be chosen independently. For these specified steps all earlier primes are known and the current prime is below 199. Thus only individual rejection tests apply. Even when a refinement stops early, its unmasked bound dominates the full integral with the stated surviving terms.

Use the [four initial lower bounds](SPLIT.md) on the 13,700 roots. For the twenty exceptions to $0.1$, add the credits to the root's lower bound. Let $g$ be the least of these sums and $0.1$, in units of $10^{-12}$. This bounds initial mass plus unused early price from below, uniformly over roots in the branch.

Let $C$ bound the [tail charge per unit moment](TWELVE.md#every-later-prime) in units of $10^{-27}$. Start at $5/(20000000-30030)^2$ and apply the recurrence backwards at every prime $H<q\le20000000$, rounding the two increments up separately. As a check, start with moment one at $H$, accumulate the charges and grow the moment forwards at scale $10^{48}$, then apply the terminal charge. Round up to the same output scale.

| $K$ | $H$ | Leaves | Backwards $C$ | Forwards | Minimum gap |
|---:|---:|---:|---:|---:|---:|
| 10 | 1693 | 56 | 93495455013101190591 | 93495454998420107814 | 35268697361 |
| 11 | 2777 | 78 | 29977060787172329137 | 29977060780439467908 | 4553315409 |
| 12 | 5261 | 107 | 7205927224186624140 | 7205927221524815081 | 1073619685 |

The gap is $1000g-v-\lceil MC/10^{12}\rceil$, in units of $10^{-15}$. Its positivity leaves strictly positive mass, a contradiction. The count follows by [simultaneous incidence](PrimePowers.lean) on an irredundant subcover.

## Reproduction

Generate the three logs as in [TWELVE.md](TWELVE.md#reproduction) and [THIRTEEN.md](THIRTEEN.md#reproduction), including the initial density checks. Then run

~~~sh
python3 Narrow.py /tmp/ten.log /tmp/eleven.log /tmp/twelve.log
bash check.sh
~~~

[Narrow.lean](Narrow.lean) checks the rounded comparison and partition of every code in each table. Its loss implication assumes the external estimate for the branch containing the code. Its three count implications assume the corresponding prime ranks. The input computations and their application to an arbitrary cover remain outside Lean.
