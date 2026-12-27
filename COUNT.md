# A uniform lower bound of 13,093 moduli

[The stronger count of 18,219](SPLIT.md) uses this argument with two rates and a correction for the initial mask.

**Computer-assisted theorem.** In any finite covering of the integers by distinct moduli $p-1$, with $p\ge5$ prime, at least **13,093** moduli have a prime divisor above 7. This applies to the original family, with no normalization of its parities. No size or exponent bound is assumed.

Write $N$ for the number of these moduli. We prove that the total mass lost after the smooth stage is at most

$$
\frac{N}{1250000}+\frac{8572573531002}{10^{14}}.
$$

A cover must lose at least $481/5000$ by the [smooth calculation](DENSITY.md). The two inequalities give $N\ge13093$. This proof uses neither the conditional numerical transfer nor the profile ledger. [The cutoff argument](FINITE.md) retains the count even when only moduli at most $2^{768}$ with prime factors at most $2^{52}$ are counted.

## A fee per modulus

Use the [redistribution and alignment argument](NINE.md#loss-at-one-prime) with caps $c_p=h(p)/20$. Use $h=20$ through 7, 36 at 11 and 13, 34 at 17 and 19, 37 at 23 and 40 thereafter. At a prime $q>7$ write each actual modulus with largest prime $q$ as $2dq^j$. Let $n$ have the independent exponent law of the earlier primes **after conditioning on the factor 2 and stripping it**. Thus this law has mass one. Put

$$
m(d)=\Pr(d\mid n)=\frac1d\prod_{p\mid d}c_p.
$$

We may include all missing earlier primes. With $K$ the sum of $q^{-j}1_{d\mid n}$ over actual labels at this step, the loss is at most $\frac12\mathbb E(c_q K-c_q+1)_+$. The factor $1/2$ is outside the expectation.

Set $L=1250000$. Drop all labels with $q^j>Lm(d)$. By the Lipschitz bound each costs at most $c_q m(d)/(2q^j)\le1/L$. For retained labels there are at most five distinct prime factors of $d$ above 7. Indeed six would give

$$
Lm(d)/q\le\frac{64L}{11\cdot13\cdot17\cdot19\cdot23\cdot29\cdot31}<1.
$$

Extra factors cannot increase this ratio. Consequently $d\le D=\lfloor 2^{\min(5,r)}L/q\rfloor$, where $r$ counts the primes strictly between 7 and $q$. For $q>10000$ even the complete retained sum is at most $D/(q-1)\le1/2$, hence the remaining loss is zero. This handles all arbitrarily large primes.

## The finite optimization

For each $q\le10000$ enumerate all retained candidates with $2dq^j+1$ prime by trial division. A group consists of all retained exponents for the same $d$. Charge just one fee $1/L$ if any group member occurs, even if several occur. Allow all members of an active group in its loss bound.

Take $A$ the largest power of $q$ with $Aq\le L$, allowing $A=1$. Put

$$
B=40A,\qquad a_d=h(q)\sum_{j\ \mathrm{retained}}\frac{Aq}{q^j},\qquad
T=(h(q)-20)Aq.
$$

For $q\ge100$ give the groups $d\le50$ their full contribution everywhere for free, subtracting their $a_d$ from $T$ and then removing them. The code checks $T>0$ whenever needed. If the total load never exceeds the threshold, the charge is zero.

For a subset $J$ of the groups, put $x_J(n)=\sum_{d\in J,\ d\mid n}a_d$. The upper bound on the loss is $\mathbb E(x_J-T)_+/(Bq)$. In this expression replace the positive part at $n>Y$ by $x_J^2/(4T)$, using $(x_J-2T)^2\ge0$. The cutoffs $Y$ are 150 million through $q=73$, 25 million through $q=113$, and zero thereafter. Write $f_n$ for the resulting function of the load at state $n$. No tail is discarded.

Let $I$ be the current set of groups and $X=x_I$. For each $d\in I$ form

$$
H_d=\frac{a_d}{Bq}\mathbb E\!\left[1_{d\mid n}\frac{f_n(X)}X\right],
\qquad
V_d=\frac{a_d}{Bq}\mathbb E[1_{d\mid n} f'_{n,-}(X)].
$$

Use zero at $X=0$ and the left derivative, in particular zero at the positive-part threshold. Two elementary bounds suffice.

1. For every $J\subseteq I$, convexity and $f_n(0)=0$ give $f_n(x_J)\le x_J f_n(X)/X$. Thus the loss less its group fees is at most $\sum_{d\in I}(H_d-1/L)_+$.
2. If $V_d\le1/L$ throughout a batch, delete that batch from $I$. For any $J$, the decrease in its charge on removing the selected batch members is at most the sum of their $V_d$, since the slopes are nondecreasing up to $X$. The decrease is covered by their fees. Therefore any upper bound on the excess for the smaller set also applies to the larger one.

[Fees.lean](Fees.lean) proves both subset inequalities for arbitrary finite mixtures after clearing denominators. For the countable law the same inequalities hold by summation of their pointwise versions. All moments here are finite since each retained list is finite. The checker takes the best bound obtained in at most 16 rounds. Early stopping is valid at every round.

## Computing the charges

The mixed moment $M_d=\mathbb E[1_{d\mid n}X]$ is exact before rounding. Define the multiplicative function $\psi$ by $\sum_{e\mid t}\psi(e)=1/m(t)$. It is nonnegative, with $\psi(p)=p/c_p-1$ and $\psi(p^j)=p^{j-1}(p-1)/c_p$ for $j\ge2$. The identity $m(\operatorname{lcm}(d,b))=m(d)m(b)/m(\gcd(d,b))$ gives

$$
M_d=m(d)\sum_{e\mid d}\psi(e)\sum_{e\mid b}a_bm(b).
$$

The program sums over multiples by sweeping each prime in decreasing index order, then over divisors in increasing order. For each $d$ start both charge computations at $M_d$. Over $n\le Y$ divisible by $d$ subtract the probability of the atom times the following quantities.

| Condition | For $H_d$ | For $V_d$ |
|---|---:|---:|
| $X\le T$ | $X$ | $X$ |
| $X>T$ | $(X-2T)^2/X$ | $X-2T$ |

Multiply the results by $a_d/(4TBq)$ and $a_d/(2TBq)$ respectively. These formulas follow by replacing the quadratic term with the positive part at the enumerated atoms. The atom factors are $1-c_p/p$ at exponent zero and $c_p(p-1)/p^{e+1}$ at exponent $e>0$. Each atom is generated once. A divisor sum gives $X$ and reversing its additions accumulates the deductions over multiples.

Use $S=10^{14}$. Mixed moments and deductions are stored in units of $B/S$, charges in units of $1/S$. Upper bounds round up and deductions round down. The signed deduction uses the **upper** atom bound when $X-2T<0$. The fee is exactly $80000000$ units.

## Reproduction and scope

~~~sh
python3 density.py
g++ -std=c++17 -O3 -fsanitize=undefined -fno-sanitize-recover=all Count.cpp -o /tmp/ep273-count
/tmp/ep273-count
bash check.sh
~~~

[Count.cpp](Count.cpp) processes all 1,225 primes in $(7,10000]$. The last positive excess is at 151. The sum is 8,572,573,531,002 units. Even after 12,842 fees the total is 9,599,933,531,002 units, strictly below 9,600,000,000,000.

With the stronger density, 13,092 fees give only 9,619,933,531,002 units, below 9,620,000,000,000. The Lean theorems [count13093](Threshold.lean) and `Fees.necessary` for the improved and baseline bounds respectively use the actual loss identity with the smooth lower bound and the excess upper bound as explicit inputs. The finite computations and the passage from alignment to the numerical excess remain external. For unrestricted $N$ the fee term can grow without bound. This theorem leaves the existence question open.

## Counts above larger cutoffs

For each cutoff $b$ let $N_b$ count the moduli with largest prime divisor greater than $b$. Keep the same caps as above. Charge the primes through $b$ after the smooth stage at their unrestricted loss $A_b$. For the primes above $b$ use only their excess $E_b$ and the fee for each actual label. In units of $10^{-15}$ the comparison is

$$
10^{15}U_7 \le A_b+E_b+800000000 N_b.
$$

Compute $A_b$ by the [first moment with two deductions](NINE.md#at-most-eight-early-primes) using the actual caps $h/20$ throughout, all earlier primes present and their identities known. Insert empty stages if necessary. At each prime set $Y=1800000000$. Reject a label only for $d\le Y$, $j\le3$ and a trial divisor at most 1000 witnessing compositeness. For the clipping deduction use only atoms $n\le Y$. Both truncations enlarge the bound. To get $E_b$, multiply the cumulative excess through $b$ in the output of Count.cpp by ten and subtract it from 85725735310020.

| $b$ | $A_b$ | $E_b$ | Minimum $N_b$ from $U_7\ge0.096$ |
|---:|---:|---:|---:|
| 7 | 0 | 85725735310020 | 12843 |
| 11 | 22366802060646 | 63749877071560 | 12355 |
| 13 | 42735221179445 | 43914480343120 | 11688 |
| 17 | 56662654881863 | 30691997063120 | 10807 |
| 19 | 66242056560692 | 22016810329160 | 9677 |
| 23 | 75576653784509 | 13918395762900 | 8132 |
| 29 | 81151054810393 | 9861610648970 | 6235 |
| 31 | 85908515847562 | 6842210779280 | 4062 |
| 37 | 89888041646702 | 4780636556950 | 1665 |

These lower bounds hold simultaneously. The sets are nested, so their sizes cannot be added. Every further four millionths of guaranteed initial density increase every lower bound by five. Hence $U_7\ge0.0962$ adds **250 to every entry** in the last column. For any cover normalized to one of the 13,699 masks certified at $0.097$, the increment over the table is 1,250 instead. Normalization modifies only smooth moduli and preserves the counts $N_b$.

~~~sh
g++ -std=c++17 -O3 Nine.cpp -o /tmp/ep273-nine
/tmp/ep273-count > /tmp/ep273-fees
/tmp/ep273-nine bands < /tmp/ep273-fees
~~~

[Bands.lean](Bands.lean) checks all nine integer comparisons and derives the lower bounds from the initial density and the corresponding loss bounds for a covering. Both numerical premises still require the external arguments above.

## Seven profiles with a formal initial bound

For the five outer profiles, 121111 and 121121, [the Lean density theorem](ExtraSavings.lean) supplies the initial bound without a search. The last column of the table increases by at least 2,200 for each outer profile, by 3,702 for 121121 and by 12,135 for 121111. For example, $N_7$ is at least 16,545 for 121121 and 24,978 for 121111. These apply when the indicated smooth residue pattern is present. [Theorem seven](SmoothBands.lean) checks the implication for integer covers with only the numerical loss bound for the prescribed schedule left as a premise. Large counts still allow arbitrarily many moduli.
