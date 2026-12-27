# Ten prime divisors through 3,600

**Computer-assisted theorem.** Every finite covering by distinct moduli $p-1$, with $p$ prime and at least 5, uses at least ten different prime divisors in $[11,3600]$. At least 255 distinct moduli are divisible by one or more of them. These are necessary conditions. No historical profile estimates enter the argument.

## Proof

Suppose the number of such primes is at most nine. Insert the smooth primes through 7, then expose the actual primes through 3600, then all primes up to the largest necessary prime. Start with the uniform measure left after deleting the 7-smooth classes. Its mass is at least $481/5000$ by the [density search](DENSITY.md). Use [capped redistribution and alignment](NINE.md#loss-at-one-prime) with cap $7/4$ through 20 million and $5/4$ later. The sum of the losses would have to equal this initial mass.

### The first nine positions

Pad the early set to nine primes in the interval if necessary, using empty steps. At a prime $q$, let $n$ have the independent aligned exponents of all earlier primes, stripping the mandatory factor 2 as in [the alignment proof](NINE.md#aligning-the-earlier-coordinates). The law has total mass $1/2$. The aligned upper charge is the integral of

$$
\left(\frac74\sum_{d\mid n}\sum_{j\ge1}
  \frac{[2dq^j+1\text{ prime}]}{q^j}-\frac34\right)_+.
$$

Split on presence among $11,13,17,19,23$. Given the exact subset through a cut, pay for these known steps with [the truncated divisor sum](NINE.md#at-most-eight-early-primes). At later steps ignore the primality test for any $d$ involving a prime beyond the cut. Thus the load is nondecreasing in each of the corresponding exponents. Coupling the exponent tails $(7/4)p^{-e}$ allows us to replace those earlier primes by the smallest consecutive primes after the cut. For a current prime $q\ge179$, drop all tests and use $\tau(n)/178$.

Maximize over increasing choices for the current prime by keeping a running maximum of the previous costs through each permitted position. Advance past that prime, allowing 179 to repeat as the symbol for the entire last interval. The cost function depends on the known subset and the number of unknown predecessors, so forgetting their identities after the maximization is valid. A price above $0.0956$ may terminate a test only by requiring refinement. Repeat with a larger divisor cutoff or split on the next prime, retaining both children. The available truncations are $3\cdot10^6,4\cdot10^7,3\cdot10^8$.

[Ten.cpp](Ten.cpp) certifies 52 terminal subsets. Their counts by cut at 23, 29, 31, 37, 41 are respectively 24, 10, 8, 6, 4. The maximum is $95524816142801/10^{15}$. We use the weaker $0.0956$.

### A sifted third moment

For every later $q$, write $n=sb$ with $s$ 7-smooth and $b$ coprime to 210. Let $k=\tau(b)$ and set

$$
N(s,t)=\#\{d\mid s:\gcd(2dt+1,15015)=1\}.
$$

Every tested successor exceeds 13. For $v$ uniform over divisors of $b$ and $j$ independently distributed with probabilities $(q-1)/q^j$, the aligned load before the cap is at most $k\,\mathbb E N(s,vq^j)/(q-1)$. Its cube is at most $k^3\,\mathbb E N(s,vq^j)^3/(q-1)^3$ by convexity. The averaging inequality holds for every finite truncation with missing mass put at zero. Increasing the truncations gives the infinite bound.

The law of $s$ has mass $4/(35s)$ at each smooth $s$. The unsifted third moment is

$$
C_7=\frac12\prod_{p\le7}\left(1+\frac{7p^2-2p+1}{(p-1)^3}\right).
$$

Indeed the successive differences of $(e+1)^3$ are $3e^2+3e+1$ for $e\ge1$. To bound the sifted moment, subtract from $C_7$ the sum of $4(\tau(s)^3-N(s,t)^3)/(35s)$ over the 5,842 smooth $s\le2\cdot10^9$. Round the starting value up and each deduction down at scale $10^{15}$. The maximum over all 6,864 residues $t\bmod15015$ coprime to 105 is $316684279506667367/10^{15}<317$, attained at 7436. Multiples of 11 and 13 are included.

Consequently the numerator for the initial third moment bound after the early primes is at most

$$
317\prod_{p\in\{11,13,17,19,23,29,31,37,41\}}
\left(1+\frac{7(7p^2-2p+1)}{4(p-1)^3}\right)<32750.
$$

Each factor decreases in $p$. For each later prime the current moment bound pays the coefficient $343/(243(q-1)^3)$, then grows by the factor in this product at $p=q$. This follows by inserting $c=7/4$ in $(cx-c+1)_+\le4c^3x^3/(27(c-1)^2)$. At 20 million use [the cubic telescope](COMPACT.md) with terminal coefficient $5/19969970^2$ for any finite continuation.

Compute the total coefficient backwards, replacing the future coefficient by its product with the growth factor plus the current charge. Round the terminal coefficient, growth increments and charges up at scale $10^{23}$. Multiplying by 32750 and rounding up to units of $10^{-15}$ gives 552265842105. A separate forward calculation gives a smaller bound.

### Conclusion

$$
\frac{95600000000000+552265842105}{10^{15}}
=0.096152265842105 < \frac{481}{5000}.
$$

This contradicts coverage. Apply the result to an irredundant subcover. The [simultaneous incidence theorem](PrimePowers.lean) forces at least $1+\sum(q_i-1)\ge255$ moduli using the ten smallest possible primes, from 11 to 43. The same moduli occur in the original cover.

## Verification

~~~sh
python3 density.py
g++ -std=c++17 -O3 -fsanitize=undefined -fno-sanitize-recover=all Ten.cpp -o /tmp/ep273-ten
/tmp/ep273-ten
python3 TenCheck.py
bash check.sh
~~~

[TenCheck.py](TenCheck.py) rebuilds the smooth table, checks the cubic moment and computes the later bound forwards using arbitrary-size integers. [Ten.lean](Ten.lean) proves the finite cubic averaging inequality, the contradiction given the two numerical estimates on a legal schedule, and the incidence implication given the rank statement. The numerical searches, construction of the aligned estimates and their application to arbitrary covering data remain external to Lean.
