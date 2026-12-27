# Conditional reductions for the large moduli

## Sixteen primes imply 2,359 moduli

Let $N$ count moduli divisible by some prime greater than 103. Suppose every irredundant subcover has at least $k>0$ distinct prime divisors above 103. For any integer $z>103$, the incidence theorem gives

$$
N\ge 1+(z-1)k-\sum_{103<q<z,\ q\ \mathrm{prime}}(z-q).
$$

Indeed each selected prime contributes at least $z-1$ except for the indicated deficits, each used at most once. With $k=16$ and $z=191$ the sum of deficits is 682. Thus $N\ge1+16\cdot190-682=2359$. [SupportSize.lean](SupportSize.lean) proves this implication, including the prime enumeration.

## The remaining numerical input

For any irredundant subcover let $d$ be the number of missing largest prime factors among the thirteen primes in $(103,173]$. Assume there are at most fifteen active primes above 103. There are at most $d+2$ later ones. In billionths, take the largest ordinary late costs in decreasing order from [Charges.lean](Charges.lean). For $d\le1$ use the first $d+1$ costs plus 198190 for the last step. If there are fewer steps the extra charge is harmless. For $d\ge2$ take the first $d+2$ ordinary costs. Write $A(d)$ for this allowance and put

$$
R(d)=\min(237000d,157000d+390000).
$$

Let $U$ be initial surviving mass, $V$ total loss and $C$ a placement credit, all in billionths. The external comparison requires

$$
U+C\ge123815000,\qquad V+C+R(d)\le 10^9 B_{173}+A(d),
$$

where $B_{173}=466229205722584649886590418608704377496695139/3778811969918623289129576693760000000000000000$. The computation uses 13,700 masks, 11,362,858 tree vertices and 8,192 selections of early primes. Its smallest lower margin before fitting the two linear bounds is $7068462767/2^{55}$ in units of total mass. The transfer estimates and completeness of the trees are external.

**Lean conclusion.** The fourteen cases give $A(d)-R(d)\le434967$, while $123815000-10^9B_{173}>435162$. Hence $U>V$, contradicting [the loss identity](DISTORTION.md). The theorem `moduliFromTransfer` uses the explicit hypothesis `Transfer`. [Terminal.lean](Terminal.lean) verifies the four Euler products and their last-step rounding from the supplied counts for 179, 181, 191 and 193. The derivation of the counts remains external.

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
