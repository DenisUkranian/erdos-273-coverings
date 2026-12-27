# Nine necessary prime divisors

**Computer-assisted theorem.** Let one residue class per distinct modulus $m=p-1$, with $p\ge5$ prime, cover the integers. Let $q_1<q_2<\cdots$ list the prime divisors above 7 of the moduli. Then $q_9$ exists and

$$
(q_4,q_5,q_6,q_7,q_8,q_9)\le(700,1200,2000,3000,5000,25000)
$$

coordinatewise. At least **213 different moduli** have a prime factor in $[11,25000]$. The [first three bounds](RANKS.md) are separate results. The proof below uses no profile ledger, no assumed numerical transfer and no upper limit on the number or size of the moduli.

## Loss at one prime

Fix a cutoff $C$ in the display and suppose that at most $k$ primes in $(7,C]$ occur, where $k$ is the corresponding rank minus one. Use the Chinese remainder theorem on the full prime powers in the period. Start with uniform mass on the coordinates through 7. Delete the smooth classes. The [external density calculation](DENSITY.md) leaves mass at least $12/125$.

Expose all other prime powers in increasing prime order, including steps with no class to delete. Set $c_q=7/4$ through $C$ and $c_q=4/3$ afterwards. At a prefix delete children hit by a modulus with largest prime $q$, then spread as much of the parent mass as possible uniformly among surviving children, each taking at most $c_q/q^a$ of that mass for coordinate $q^a$. If the blocked fraction is $\alpha$, the fraction lost is $(c_q\alpha-(c_q-1))_+$. A cover loses all starting mass.

Each modulus at this step is uniquely $2dq^j$ with $j\ge1$ and all primes of $d$ smaller than $q$. It contributes at most $q^{-j}$ to $\alpha$ when its earlier coordinates match, zero otherwise. Distinctness gives at most one such label for each $(d,j)$.

## Aligning the earlier coordinates

Let $\mu$ have mass at most one and let $\mu(A_i)\le b_i\le1$. For nonnegative weights and threshold,

$$
\int\Big(\sum_i w_i1_{A_i}-t\Big)_+\,d\mu
\le\int_0^1\Big(\sum_i w_i1_{s<b_i}-t\Big)_+\,ds.
$$

Indeed, if the positive set has mass $u$, the left side is at most $\sum_i w_i\min(u,b_i)-tu$. This is the integral before taking the positive part on $[0,u]$ on the right.

Apply this result to the last earlier coordinate conditional on its prefix. Then fix the new uniform variable and repeat backwards. Each label requires a match in every coordinate, so a failed test simply sets its weight to zero. The conditional laws can depend on the entire past. Smooth deletion can be included as zero mass in the last smooth coordinate. [Alignment.lean](Alignment.lean) proves both the one-coordinate inequality and its iteration for finite rational grids after clearing denominators.

For a required power $p^e$ with $e>0$, the conditional bound is $c_p/p^e$, taking $c_p=1$ through 7. Aligned hits therefore have the form $Z_p\ge e$ for independent exponents with these tail probabilities. Extend the geometric tails beyond the actual exponents to allow extra labels. All labels require a factor 2. The event $Z_2\ge1$ has probability $1/2$ and $Z_2-1$ there has the original geometric law. Strip this factor and write $n$ for the product of the remaining powers. Use its law $\pi$ **with total mass $1/2$**. Missing smooth primes may be inserted. For earlier primes we have

$$
T(d)=\sum_{d\mid n}\pi(n)=\frac1{2d}\prod_{p\mid d}c_p,\qquad
\sum_n\pi(n)\tau(n)=\frac12\prod_p\left(1+\frac{c_p}{p-1}\right),
$$

where $d$ uses only those primes and $\tau$ counts divisors. The local atom is $1-c_p/p$ at zero and $c_p(p-1)/p^{e+1}$ at $e>0$. At $q$ the loss is at most

$$
\sum_n\pi(n)(c_q X(n)-(c_q-1))_+,\qquad
X(n)=\sum_{d\mid n}\sum_{j\ge1,\ 2dq^j+1\ \mathrm{prime}}q^{-j}.
$$

All enlargements follow first for finite lists and then by the convergent first moment above.

## At most eight early primes

[Nine.cpp](Nine.cpp) splits on the subset present among $11,13,17,19,23,29$. When the first five are present it splits also on 31, giving 66 cases. In the initial subset use the actual primes. For a later step with $r$ earlier primes beyond this subset, drop the primality test for **every** $d$ involving one of these $r$ primes. With those tests dropped, the load is nondecreasing in their exponents and independent of their identities. Replacing them in order by the first $r$ primes beyond the split point (29 or 31) only increases their exponent tails, as seen by using the same uniform variables.

Keep the actual current $q$ below 127. Represent every $q\ge127$ by 127 with all tests dropped. This bounds the load by $\tau(n)/126$. For a tested $d\le Y$ reject $j\le3$ only on finding a prime divisor at most 1000 whose square does not exceed $2dq^j+1$. Take $Y=10^7$, or $3\cdot10^7$ when splitting on 31. Retain all other labels, including every higher power. Write $R(d)$ for the sum of rejected weights $q^{-j}$ and $X^*(n)=\tau(n)/(q-1)-\sum_{d\mid n}R(d)$. With $c=7/4$ use the upper bound

$$
\frac c{q-1}\sum_n\pi(n)\tau(n)
-c\sum_{d\le Y}T(d)R(d)
-\sum_{n\le Y}\pi(n)\min(cX^*(n),c-1).
$$

This is the identity $z_+=z+(-z)_+$ in the form $(h-t)_+=h-\min(h,t)$, omitting only a nonnegative deduction for $n>Y$. The program enumerates products up to $Y$ one prime at a time. It computes divisor sums by adding the entry for $n/p$ to that for $n$ in increasing exponent order for each $p$.

For each subset, maximize the sum of the remaining charges over increasing primes through 127, allowing 127 to repeat. At fixed depth the earlier replacement list is fixed. For each possible next prime, take the maximum accumulated charge permitting that prime, add its charge and move to the following index, staying at 127 at the end. This is the prefix maximum in the code. The program checks that the upper bounds for all smaller counts are at most the bound for $k$.

## All primes after the cutoff

For $c=4/3$, $(cX-(c-1))_+\le4X^2/3$ by squaring $2X-1$. Since $X\le\tau(n)/(q-1)$, charge $4W/(3(q-1)^2)$ with

$$
W=\sum_n\pi(n)\tau(n)^2
=\frac12\prod_p\left(1+c_p\frac{3p-1}{(p-1)^2}\right).
$$

Indeed the successive differences of $(e+1)^2$ are $2e+1$. Start with $105/4$ from the four smooth primes and multiply by the factors for the $k$ smallest primes above 7, which dominate all possible choices. Charge every prime above $C$ through $N=20000000$, then multiply the running weight by its corresponding factor after each charge. Inserting absent primes only increases the bound. For all later primes together add $27W/(20(N-30030))$ by [the telescoping inequality](GAP.md#3-every-prime-beyond-the-cutoff).

## Exact comparison

The unit is $10^{-15}$. Round first moments, upper products, charges and the remainder up. Round atom and divisibility masses and both deductions down. The rejection weights use exact denominator $q^3$. All totals are strictly below $96\,000\,000\,000\,000$, contradicting coverage.

| $k$ | $C$ | Through $C$ | Above $C$ | Total |
|---:|---:|---:|---:|---:|
| 3 | 700 | 57032397958295 | 37049600985571 | 94081998943866 |
| 4 | 1200 | 66440717825564 | 25396749224529 | 91837467050093 |
| 5 | 2000 | 76131041134549 | 17273740987541 | 93404782122090 |
| 6 | 3000 | 82252021591125 | 12800328720381 | 95052350311506 |
| 7 | 5000 | 87381035644884 | 8390705487446 | 95771741132330 |
| 8 | 25000 | 94065754890934 | 1602205416561 | 95667960307495 |

Apply the result to an irredundant subcover. By [simultaneous incidence](PrimePowers.lean), the nine primes require at least $1+\sum_{i=1}^9(q_i-1)\ge213$ different moduli in their union. The nine smallest possibilities are $11,13,17,19,23,29,31,37,41$. [Nine.lean](Nine.lean) proves this implication with the rank premise explicit. The arithmetic search, density search and their application to a cover are outside Lean.

## Reproduction

~~~sh
python3 density.py
g++ -std=c++17 -O3 -fsanitize=undefined -fno-sanitize-recover=all Nine.cpp -o /tmp/ep273-nine
/tmp/ep273-nine
bash check.sh
~~~
