# Two conditional reductions for the large moduli

## Fourteen primes imply 1,989 moduli

Suppose every irredundant subcover contains at least fourteen distinct prime divisors above 103. By [the incidence bound](README.md), already $178\cdot14-503=1989$ of its moduli contain such a divisor. These moduli also occur in the original cover. It suffices to count distinct *largest* prime factors above 103 since these are among the prime divisors.

[Fourteen.lean](Fourteen.lean) proves this implication for arbitrary integer covers. The separate estimate forcing fourteen primes in the $p-1$ problem is an **external hypothesis**.

## A weaker input using individual loss bounds

**Open input.** For each irredundant subcover let $E$ be the set of distinct largest prime factors exceeding 103. A sufficient input to [PriceHypothesis](Conditional.lean) is

$$
\max E>173,\qquad
0.122040\le B_{103}+10^{-9}\sum_{q\in E}C(q),
$$

where $B_{103}=1294950068133602886722603727026323/10898711098236600320000000000000000$. Here $C(q)=255000$ above 173 and $340000$ otherwise, except for the following six values.

| $q$ | 107 | 109 | 113 | 127 | 131 | 137 |
|---|---:|---:|---:|---:|---:|---:|
| $C(q)$ | 517420 | 484205 | 487410 | 378156 | 395126 | 349634 |

**Implication verified in Lean.** The sum must exceed 3,223,191. With at most eight primes, one above 173, it is at most $255000+7\cdot340000+571951=3206951$. The last term is the sum of the six excesses over 340000. Hence there are at least nine primes. The eight smallest possible earlier primes are $107,109,113,127,131,137,139,149$. The largest is at least 179. The incidence inequality gives

$$
N(E)\ge1+106+108+112+126+130+136+138+148+178=1183.
$$

Every counted modulus has a prime factor greater than 103. Removing redundant classes cannot increase that count. [Support.lean](Support.lean) checks the arithmetic and [Conditional.lean](Conditional.lean) handles arbitrary integer coverings under the stated hypothesis.

The two numerical inequalities in this section have no Lean proof here. The unconditional theorems in the [main note](README.md) do not use them.
