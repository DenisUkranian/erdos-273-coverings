# Nine prime divisors in shorter intervals

**Computer-assisted theorem.** For any finite cover by distinct moduli $p-1$ with $p\ge5$ prime, the first nine distinct prime divisors $q_i>7$ of the moduli exist and satisfy the following bounds. Each count refers to distinct moduli with at least one prime divisor in the indicated range.

| $i$ | $q_i$ at most | Prime range | Moduli at least |
|---:|---:|---:|---:|
| 1 | 17 | 11–17 | 11 |
| 2 | 31 | 11–31 | 23 |
| 3 | 53 | 11–53 | 39 |
| 4 | 103 | 11–103 | 57 |
| 5 | 167 | 11–167 | 79 |
| 6 | 271 | 11–271 | 107 |
| 7 | 419 | 11–419 | 137 |
| 8 | 719 | 11–719 | 173 |
| 9 | 4397 | 11–4397 | 213 |

These are nested counts. They cannot be added.

## Proof

The [first rank](FIRST.md) starts the induction. For each later rank suppose there is no further prime up to the proposed bound. The previous ranks give exactly the stated number of earlier primes. Insert every prime starting from the next possible prime as a step, including absent primes. The smooth stage leaves at least $12/125$ by [the external calculation](DENSITY.md).

Apply the [divisor averaging calculation](FIRST.md) with the following change throughout. Since 11 and 13 can now occur, allow all 6,864 residues coprime to 105 modulo 15015. The divisibility tests remain valid since every tested successor is at least 23. The exact short test now starts at 11. For ranks two and three use cap $7/4$ through 17 and the previous caps from 19 on. Charge the individual earlier primes and the entire continuation together.

* For rank two, try $q_1\in\{11,13,17\}$ and continue from 37.
* For rank three, try the fifteen pairs $q_1<q_2$ with $q_1\le17$ and $q_2\le31$, then continue from 59.

For ranks four through nine, put $k=i-1$. Use cap $7/4$ for all $k$ earlier primes. Charge their losses by the [early bounds](NINE.md#at-most-eight-early-primes). Use divisor averaging from the indicated restart onward, with the original caps from that point.

To bound this continuation, use the maximum residue curve for every divisor containing an unspecified earlier prime. In particular, for these divisors discard the test at the individual integer even when that test would be available. With this change the charge depends on the unspecified primes only through their exponents in the random product. Indeed the average multiplied by the divisor count is a sum over divisors. Increasing one exponent retains all old terms, adds nonnegative terms, and decreases the threshold $u_k$ in the averaging formula, where the index there is the divisor count. Every upper curve is nonincreasing in its threshold. Thus we may couple each unspecified prime to a smaller one using the same uniform variable, since the tails $(7/4)p^{-e}$ only increase. The second-moment product beyond 20,000 increases as well.

For rank four, split on the presence of 11. If it occurs, preserve its powers in the short test and use 13 and 17 as the two unspecified primes. Otherwise use 13, 17 and 19 as unspecified primes. For every higher rank replace the unspecified primes by the first $k$ primes above 7. In the divisor table the zero index now also collects divisors containing an unspecified prime. Such a divisor keeps that property under every subsequent multiplication.

All charges are in units of $10^{-15}$. The first two rows below include the earlier primes in the last column directly.

| Rank | Restart | Earlier bound | Continuation | Total |
|---:|---:|---:|---:|---:|
| 2 | 37 | included | included | 84907958557160 |
| 3 | 59 | included | included | 92669092275827 |
| 4 | 107 | 57032397958295 | 35667140097256 | 92699538055551 |
| 5 | 173 | 66440717825564 | 28704425957154 | 95145143782718 |
| 6 | 277 | 76131041134549 | 18768759847223 | 94899800981772 |
| 7 | 421 | 82252021591125 | 13210007208313 | 95462028799438 |
| 8 | 727 | 87381035644884 | 7785182433772 | 95166218078656 |
| 9 | 4409 | 94065754890934 | 1879748140756 | 95945503031690 |

Each total is strictly below $96\,000\,000\,000\,000$, contradicting coverage. To deduce the counts take an irredundant subcover, which satisfies the same rank bounds. Apply [simultaneous incidence](PrimePowers.lean) to its first $i$ prime divisors above 7 and use the $i$ smallest possible primes for the lower bound $1+\sum_{j\le i}(q_j-1)$. Every counted modulus belongs to the original family.

## Reproduction

~~~sh
python3 density.py
g++ -std=c++17 -O3 Nine.cpp -o /tmp/ep273-nine
g++ -std=c++17 -O3 First.cpp -o /tmp/ep273-first
/tmp/ep273-first
/tmp/ep273-nine > /tmp/ep273-early
/tmp/ep273-first ranks < /tmp/ep273-early
bash check.sh
~~~

The numerical results use two independent bounds on different prime ranges with matching caps. Neither calculation uses the profile ledger. [Nine.lean](Nine.lean) proves the general incidence conversion and the 213 count conditional on the ninth rank. The averaging inequality is [formal](DivisorAverage.lean), while the density, numerical rank estimates and their application to arbitrary covers remain outside Lean.
