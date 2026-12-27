# Three prime divisors are necessary in bounded intervals

**Computer-assisted theorem.** In every cover let $p_1<p_2<\cdots$ be the distinct prime divisors above 7 of the moduli. At least three exist, and
$$
p_1\le29,\qquad p_2\le67,\qquad p_3\le271.
$$
Consequently at least **39 distinct moduli** have a prime divisor in $[11,271]$. There is no bound on the number, exponents or sizes of the other factors. This argument does not use the historical profile ledger.

## Proof

The first bound is the [gap theorem](GAP.md). We use the same loss calculation, with two changes.

**Allow a specified prime or pair before the gap.** Include just these early primes in the Euler products before restarting at the indicated cutoff. Smaller prime factors other than $2,3,5,7$ and the specified ones are absent under the hypothesis being tested. Distort once per entire prime power, even when a step has no classes to delete. Set the cap to $5/3$ at each permitted prime in $[11,29]$, retaining the original caps from 31 onward. In the separate test for the pair $(11,13)$ use $9/5$ at 11 and 2 at 13.

An early prime can divide $W=15015$. Index the residue table by **all 6864 residues coprime to 105** modulo $W$. In the update for a power $p^j$ add the old mass at $r$ times the local factor to the cell at $rp^j$. Several source cells can contribute to the same destination. The lower bound remains valid by addition. The test for $2dn+1$ is still necessary since it is at least 23. The upper bound on the maximum diagonal is now $1086999414794646/10^{14}$.

**Use the mass available to a projected pair.** Let $U$ be the initial surviving fraction and $u=12/125\le U$. Multiply the entire loss argument by $u/U$. A cover must lose exactly $u$ after this rescaling. All former upper estimates still apply. Each projected intersection also has rescaled mass at most $u$ by conservation.

At a specified prime $q$ retain just the ordered pairs with both earlier rough parts equal to 1, both exponents at $q$ equal to 1, and smooth indices $1\le d,e\le5$ for which $2dq+1,2eq+1$ are prime. Both indices are in $D(q)$. Before applying the mixed-sum estimate, the unscaled majorant contains $1/(2\operatorname{lcm}(d,e))$ for each such pair. They belong to the same diagonal so the mixed-sum estimate keeps these terms unchanged. A missing class can be included with zero actual contribution. We can therefore deduct
$$
\frac{c_q^2}{4(c_q-1)q^2}
\sum_{d,e}\left(\frac1{2\operatorname{lcm}(d,e)}-u\right)_+.
$$
The subtraction precedes the upper approximation of the full diagonal. It is not an additional sieve deduction for a deleted candidate. The checker tests primality exactly on these small indices and rounds every deduction down.

## Finite comparisons

All figures in the table are upper bounds on the **rescaled total** in units of $10^{-14}$. The contradictory threshold is $9,600,000,000,000$.

| Permitted primes before restart | Restart | Cases | Largest upper bound |
|---|---:|---:|---:|
| One prime in $[11,29]$ | 71 | 6 | 9,443,641,375,536 |
| Two primes, ordinary cases | 277 | 67 | 8,392,887,202,879 |
| 11 and 17 | 277 | 1 | 7,453,391,851,276 |
| 11 and 13 | 277 | 1 | 9,573,457,865,721 |

If a second prime at most 67 were absent, the first line would apply. Hence $p_1\le29$ and $p_2\le67$. This gives exactly 69 ordered choices with $p_1<p_2$. If a third prime at most 271 were absent, one of the other lines would apply. There are no primes in the intervening gaps 68 through 70 and 272 through 276.

For the 67 ordinary pairs the initial two steps use the diagonal calculation. Bound each subsequent diagonal by the maximum over residues. The resulting charge is at most the product of this maximum, the two Euler factors and $138702395845/10^{14}$. This last number is the result of the scalar suffix calculation starting at 277 with unit weight. It uses the same unbounded remainder as the gap theorem. The two specially evaluated pairs instead retain the full residue and small-integer tables. For $(11,13)$ the calculation gives $10297017717867-588254132226-135305719920=9573457865721$.

## Counting consequences

Take an irredundant subcover. The [simultaneous incidence inequality](README.md) for its three smallest prime divisors above 7 gives at least $1+10+12+16=39$ moduli with a prime factor between 11 and 271. If the [additional conditional sixteen-prime comparison](CONDITIONAL.md) holds, use the two primes through 67 together with sixteen above 103. The same incidence inequality then gives at least $2359+10+12=2381$ moduli with a prime factor greater than 7. The third small prime might also be among those above 103, so it is not added again.

[RankInput, fromRanks and fromBoth](Ranks.lean) make the numerical premise and the two implications explicit. Only the second count needs the conditional sixteen-prime input. The finite loss comparisons and $U\ge12/125$ remain outside Lean.

## Reproduce

```sh
python3 density.py
g++ -std=c++17 -O3 Gap.cpp -o /tmp/ep273-gap
/tmp/ep273-gap
/tmp/ep273-gap ranks
bash check.sh
```

The rows starting with one or two allowed primes show charges before the mass deduction. The lines beginning with `ordinary` and `adjusted` report the bounds after deduction. The program exits unsuccessfully if any required strict comparison fails.
