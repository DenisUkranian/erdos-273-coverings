# A prime divisor between 11 and 29 is necessary

**Computer-assisted theorem.** In any finite covering by distinct moduli $M=p-1$ with $p\ge5$ prime, some modulus has a prime divisor in $\{11,13,17,19,23,29\}$. The same holds for every subcover. There is no bound on the number of moduli or their exponents. This argument uses [the 7-smooth density calculation](DENSITY.md) and [Gap.cpp](Gap.cpp). It is independent of the conditional profile ledger and its pricing tables.

In fact let $E$ consist of the moduli having at least one of these six factors. We obtain the necessary condition
$$
\sum_{m\in E} \frac{1}{m}\prod_{p\mid m,\ p\ge31\ \mathrm{prime}} c_p
\ \ge\ \frac{274766023409}{10^{14}}.
$$
Here the caps $c_p$ on the intervals $[31,100]$, $(100,500]$, $(500,5000]$, $(5000,20000000]$ and $(20000000,\infty)$ are respectively $5/4,4/3,3/2,5/3,4/3$.

## 1. Reduce pairs to one variable

Start with uniform mass on a period containing the full powers of the primes below 31 and delete the 7-smooth classes. Use [capped redistribution](DISTORTION.md) to handle all classes outside $E$ in order of largest prime $q\ge31$. Include a single step for the entire power of each prime, including any powers needed only by $E$. Empty steps do no harm. A class handled at $q$ has the unique form
$$
m=2d v q^j,\qquad j\ge1,
$$
where $d$ has all prime factors at most 7 and the prime factors of $v$ lie in $[31,q)$. Write $D(n)$ for all such smooth $d$ for which $2dn+1$ is prime. It is safe to use any superset. Put
$$
H(n)=\sum_{d,e\in D(n)}\frac1{2\operatorname{lcm}(d,e)}.
$$
The mixed sum with $d\in D(n),e\in D(n')$ is at most $(H(n)+H(n'))/2$. Indeed the kernel is the Gram matrix of indicators of divisibility by $2d$ on any common period. Use the nonnegativity of the squared difference, first on finite truncations. The unrestricted diagonal is the convergent product
$$
\frac12\prod_{p\in\{2,3,5,7\}}\sum_{a\ge0}(2a+1)p^{-a}=105/4.
$$

The projected fraction of a class is $q^{-j}$. For two classes their joint projection has mass bounded by the cylinder estimate with denominator $2\operatorname{lcm}(d,e)\operatorname{lcm}(v,w)$ and numerator $\prod_{p\mid vw}c_p$. Expand the second moment, apply the mixed-sum bound, and exchange the two summation indices in one half. All added terms are nonnegative. The loss at $q$ is at most
$$
\frac{c_q^2}{4(c_q-1)(q-1)^2}
\sum_{v\ge1} a_q(v)\sum_{j\ge1}\frac{q-1}{q^j}H(vq^j).
$$
The support of $a_q$ consists of products of powers of earlier primes $p\ge31$. Its local factors at exponent $i$ are
$$
a_p(0)=1+\frac{c_p}{p-1},\qquad
a_p(i)=\frac{c_p}{p^i}\left(i+1+\frac1{p-1}\right)\quad(i\ge1).
$$
These follow by summing $c_p^{[i+k>0]}p^{-\max(i,k)}$ over $k\ge0$. The total mass $P_q$ is the product of $1+c_p(3p-1)/(p-1)^2$ over the earlier primes. One can insert every missing prime as an empty step and enlarge the set of possible labels. No stochastic independence of the actual residues is assumed.

## 2. Finite calculation

Use $W=15015$, $T=20000$ and integer units of $1/S=10^{-14}$. For each unit $r$ modulo $W$, bound $H(n)$ when $n\equiv r$ by $G(r)$. For $d\le220000$ keep only $\gcd(2dr+1,W)=1$. A genuine prime successor is larger than 13. For actual $17\le n\le T$ also compute a separate upper bound $J(n)$ by trial division through 5000, accepting untested candidates. In both calculations retain every smooth $d$ above the cutoff.

To check the infinite part of this diagonal calculation, let $K(d,e)=1/(2\operatorname{lcm}(d,e))$ and $B$ be the 863 smooth integers through the cutoff. Twice the complete row sum at $d$ is
$$
C_d=\prod_{p\le7,\ p\ \mathrm{prime}}p^{-\nu_p(d)}(\nu_p(d)+1+1/(p-1)).
$$
The part outside $B$ in both indices is $105/4-\sum_{d\in B} C_d+\sum_{d,e\in B}K(d,e)$. For each restored index $d$ add $C_d-2\sum_{e\in B}K(d,e)$ and add the full square on restored indices. The code rounds positive summands up and subtractions down.

For $q\le T$ the state holds an upper bound on $P_q$, lower bounds $A_r$ for the masses grouped by $v\bmod W$, and lower masses $B_v$ at individual small integers. Start both lower tables at unit mass on 1. Update them by the local factors above. The residue table keeps exponents through four. A discarded individual index cannot later decrease. With $G_* = \max G$, start the inner double sum at $P_q G_*$. For each $1\le j\le4$ subtract $(q-1)/q^j$ times
$$
\sum_r A_r(G_*-G(rq^j))+
\sum_{v q^j\le T} B_v\big(G(vq^j)-J(vq^j)\big)_+.
$$
The second deduction uses only the improvement over the first. The two lower tables need not represent the same truncation. Every omitted summand retains its initial upper bound.

At $T$ take the worst multiplier $u$ among all units modulo $W$ in
$$
P G_* - \sum_r A_r(G_*-G(ru)).
$$
This controls every continuation since the product of the new prime powers, including $q^j$, is a unit. For later primes through $N=20000000$ multiply by the successive Euler factors after charging the quadratic cost. All divisions in the upper estimates round up. Deductions round down.

## 3. Every prime beyond the cutoff

For the $i$-th prime $q>N$ in increasing order, starting at $i=0$, put $x=N-30030+5i$. Then $q-1\ge x$ since each block of 30030 consecutive integers contains at most 5760 such primes. With weight $w$, the charge at cap $4/3$ is at most $4w/(3x^2)$ and the next weight is at most $w(1+4/x+8/(3x^2))$. For $x\ge616$,
$$
\frac{4}{3x^2}+\frac{27}{20(x+5)}
\left(1+\frac4x+\frac8{3x^2}\right)\le\frac{27}{20x}.
$$
Telescope, discarding the nonnegative final term. [Wheel.lean](Wheel.lean), [Potential.lean](Potential.lean) and [Remainder.lean](Remainder.lean) prove this entire last comparison after clearing common denominators, for every finite increasing list satisfying the charge and growth inequalities.

## 4. Exact outputs and conclusion

Run the following commands with assertions enabled.

```sh
python3 density.py
g++ -std=c++17 -O3 Gap.cpp -o /tmp/ep273-gap
/tmp/ep273-gap
```

| Smallest allowed prime after 7 | Through 20,000 | Next range | Above 20 million | Total in units of $10^{-14}$ |
|---:|---:|---:|---:|---:|
| 29 | 11038480429797 | 397795445682 | 46704652018 | 11482980527497 |
| 31 | 8935260595799 | 348997985015 | 40975395777 | 9325233976591 |
| 71 | 2955955933977 | 165870208311 | 19474564580 | 3141300706868 |
| 101 | 1837156389358 | 124696939089 | 14640456261 | 1976493784708 |

For 31 the total is less than $12/125$. At least $274766023409/10^{14}$ of the initial unit mass survives. A cover must put all of it in $E$. Apply the cylinder bound to each remaining class and sum. [Reserve.lean](Reserve.lean) proves this step for signed residues. Its theorem `gapReserve` takes the density and initial loss bounds as explicit hypotheses. There is a second route independent of the density search. Start at 71 and reserve all moduli with a prime divisor in $[11,67]$. The Lean lower bound $0.0334745$ exceeds the total charge $0.03141300706868$ by $0.00206149293132$. Thus this larger reserved set must contribute at least that much weighted reciprocal mass, now using only caps for primes at least 71. The theorem `reserve71` in [ProfileBudget.lean](ProfileBudget.lean) uses the upper bound on total loss as its only numerical hypothesis. The calculation at 101 gives an additional check. The 29 calculation does not rule out that starting prime. These are upper bounds on loss, not constructions.

The two finite computations and the Euler product reduction are outside Lean. The formalized loss identity, quadratic and cylinder bounds, and unbounded last comparison do not assume their numerical outputs.
