# A factor 11, 13 or 17 is necessary

**Computer-assisted theorem.** Suppose a finite family of one class per distinct modulus $p-1$, with $p\ge5$ prime, covers the integers. Let $E$ be the moduli divisible by 11, 13 or 17. Then

$$
\sum_{m\in E}\frac1m\prod_{\substack{p\mid m\\p\ge19\ \mathrm{prime}}} c_p
\ \ge\ \frac{8256705546140}{10^{15}}.
$$

In particular $E$ is nonempty. The caps $c_p$ through 47, 100, 5000, 20000 and 20000000, respectively, are $27/20,5/4,4/3,3/2,5/3$. Beyond that take $4/3$. This proof is independent of the profile ledger. It bounds all primes and arbitrary prime powers.

## Separate a random divisor

Hold back $E$. Begin with the coordinates through 17, removing only the 7-smooth classes. The [density calculation](DENSITY.md) leaves at least $481/5000$. Expose primes $q\ge19$ by [capped redistribution and alignment](NINE.md#aligning-the-earlier-coordinates), processing only classes outside $E$. Include any needed empty steps. Missing intermediate primes can be inserted as well.

After stripping one factor 2, write the aligned integer as $sb$ where $s$ is 7-smooth and $b$ has primes in $[19,q)$. The measure of $s$ is $4/(35s)$ with total $1/2$. Independently, the exponents in $b$ have tails $c_p/p^e$ for $e\ge1$. Write $k=\tau(b)$. For fixed $s,b$, choose a uniform divisor $v$ of $b$ and independently choose $j\ge1$ with probability $(q-1)/q^j$. Let $N(s,t)$ count the divisors $d\mid s$ for which $2dt+1$ is prime. Supersets are allowed.

The aligned load is at most $k\,\mathbb E_{v,j}N(s,vq^j)/(q-1)$ by summing the weights $q^{-j}$ of all possible labels. Put

$$
G(t,u)=\sum_s\frac4{35s}(N(s,t)-u)_+,\qquad
u_k=\frac{(q-1)(c_q-1)}{k c_q}.
$$

The positive part of a mean is at most the mean of the positive parts. The loss at $q$ is therefore bounded by

$$
\frac{c_q}{q-1}\,\mathbb E_{b,v,j}\big[k G(vq^j,u_k)\big].
$$

[DivisorAverage.lean](DivisorAverage.lean) proves the finite averaging inequality. For geometric weights one can first omit all powers past any fixed depth and let the depth increase. The bound follows by monotone convergence.

## Computing the smooth sum

[First.cpp](First.cpp) uses units $1/S=10^{-15}$. For $t\le160000$ it rejects a divisor $d\le Y=30000000$ only upon finding a prime factor of $2dt+1$ at most 1000 whose square is at most that number. Alternatively, at any $t$, test coprimality with $W=15015$. This is necessary since $2dt+1>13$. Every possible $t$ is a unit modulo $W$. The latter test depends only on $t\bmod W$ and gives 5,760 curves. Divisors above $Y$ are always retained.

For either test start at $35/16$, the full sum of $\tau(s)$ with weights $4/(35s)$. Subtract $1/(2d)$ for each rejected $d$ to get the corresponding mean. This is exact before rounding since the weight of the multiples of $d$ is $1/(2d)$. For the 2,707 smooth $s\le Y$, compute the retained counts $N$ by a divisor sum. Subtract also

$$
\sum_{s\le Y}\frac4{35s}\min(N(s,t),u).
$$

This bounds $G(t,u)$ above. The code rounds $u$ down to multiples of $1/256$ and caps it at 170. Counts at least 170 can therefore share one histogram entry. All deductions round down. Use the maximum over the residue curves, improved when possible by the individual test on small $t$.

## Tracking the rough factors

Start the table at $(k,v)=(1,1)$ with mass one. Each cell lower bounds the expected number of divisors represented there with that $k$. A new prime $p$ of exponent $e$ multiplies $k$ by $e+1$ and yields one copy at each $vp^i$ for $0\le i\le e$. Multiply each copy by the exponent probability, namely $1-c_p/p$ at zero or $c_p(p-1)/p^{e+1}$ otherwise. Index zero groups divisors already too large to use the small test at any future step. The program rounds down, drops exponents above nine and states with $k>1024$, and removes cells below 16 units.

All omitted mass is paid for. Let $G_*$ be the maximum residue mean. Start at $G_*\,\mathbb E k$ using the complete product $\mathbb E k=\prod_{19\le p<q}(1+c_p/(p-1))$ over primes. On each recorded cell deduct its mass times the improvement from $G_*$ to the maximum residue curve at $u_k$. For each $vq^j\le160000$ deduct the further improvement from the small test with weight $(q-1)/q^j$. These deductions are nonnegative. The remaining expression is multiplied by $c_q/(q-1)$, rounding up.

## An unbounded remainder

For each residue curve bound the second moment of $N$ by

$$
\frac{105}4-\sum_{s\le Y}\frac4{35s}\big(\tau(s)^2-N(s,t)^2\big).
$$

The initial constant is the full smooth second moment. The maximum upper bound $H$ is $9259438423543962/S$. Squaring the mean over $v,j$ costs at most the mean of the square. The quadratic bound $(cx-c+1)_+\le c^2x^2/(4(c-1))$ therefore charges at most

$$
\frac{c_q^2}{4(c_q-1)(q-1)^2}\ H\prod_{19\le p<q}
\left(1+c_p\frac{3p-1}{(p-1)^2}\right)
$$

with the product over primes. It is the product for $\mathbb E k^2$. Use this after 20,000 through 20 million, then apply the [telescoping bound](GAP.md#3-every-prime-beyond-the-cutoff) to the running weight. Upper products round up.

| Prime range | Upper loss in units of $10^{-15}$ |
|---|---:|
| 19 through 20,000 | 79,228,562,695,918 |
| Above 20,000 through 20 million | 7,799,053,522,256 |
| All larger primes | 915,678,235,686 |
| Total | 87,943,294,453,860 |

The surviving mass is at least $481/5000-87943294453860/S$. Each held-back class has at most the mass given by its summand in the theorem by the cylinder bound. Summing proves the claim. The Lean theorem `firstReserve` checks the earlier subtraction with $12/125$ against the actual loss and reserve under the two numerical premises. The stronger density increases the difference by $1/5000$. The enumeration and the conversion of these products to a numerical loss bound are external.

## Verification

~~~sh
python3 density.py
g++ -std=c++17 -O3 -fsanitize=undefined -fno-sanitize-recover=all First.cpp -o /tmp/ep273-first
/tmp/ep273-first
bash check.sh
~~~
