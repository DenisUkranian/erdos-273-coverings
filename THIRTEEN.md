# The thirteenth prime divisor

**Computer-assisted theorem.** Every covering with distinct moduli $p-1$ for primes $p\ge5$ has at least thirteen distinct prime divisors of its moduli between 11 and 17,200. At least **411** moduli contain such a prime. The proof is uniform in the number of moduli, their size and exponents. The conditional table of 19 profiles is not required.

## Proof

Suppose at most twelve such primes occur. Complete the list to twelve with empty steps. Use the [ordered-prime argument](TWELVE.md) with successive caps
$$
(166,171,174,175,196,197,196,200,208,220,229,232)/100.
$$
For empty steps the same full candidate lists give upper bounds. Write $U$ for the unnormalized mass of the smooth holes. The deficit to bound is total loss minus $U$. In each leaf $v$ is the early price rounded up in units of $10^{-15}$.

If 11, 13, 17, 19 are not all present in the padded list, $v\le96150000000000$ and $U\ge0.0962$. Otherwise $v\le98350000000000$ and we claim that the initial mass plus an unused part of this early price is at least **0.0984**.

### Credit for the first four primes

Apply the [smooth search and mask compression](SPLIT.md) using digit order $(6,5,4,3,2,1,0)$. Only ten of the 13,700 roots need a credit since the others have $U\ge0.0984$. At root 5512 the initial lower bound is $0.0962$ and on the other nine it is $0.097$.

At one of the first four steps let $q$ be the current prime and $c$ its cap. Each previous prime is specified. Let $\pi(n)$ be the aligned atom mass including the factor $1/2$ and $h(g)$ the fraction missing from the compressed initial mask on the bucket $g=\gcd(n,360)$. For $n\le10^6$ put
$$
z(n)=\sum_{d\mid n}\sum_{j=1}^4 q^{-j}
[2dq^j+1\text{ passes the trial divisions and the base-two Fermat test}].
$$
These terms survive every version of the rejection test. The price compares against an enlarged load, so passing the tests need not imply primality. Indeed the exact aligned loss with the live mask is bounded by the integral of the enlarged positive part times $1-h(g)$. The unmasked upper bound therefore has unused price at least
$$
\sum_{n\le10^6} \pi(n)h(\gcd(n,360))\big(c z(n)-(c-1)\big)_+ .
$$
This comparison precedes rounding. It holds for each refinement, hence also for the least price. An empty step has zero loss and the full candidate majorant can still be used. Round down separately for each prime at scale $10^{12}$. The sum of the four credits is at least 2490087140 in these units on 5512 and at least 1609546915 on the other nine. This proves the claim.

### Partition and tail

Read the twelve presence bits for the primes from 11 through 53, starting with the most significant bit. There are 107 disjoint intervals of codes, of which 48 start at or above 3840. Subtract 2200000000000 from $v$ on these 48 intervals. The maximum adjusted price is 96145150143362. In either case the early loss minus initial mass is at most the adjusted price minus 96200000000000 in units of $10^{-15}$.

The [third-moment recurrence](TWELVE.md#every-later-prime) with all twelve caps gives an initial moment at most 95077. Starting at 17203 and using the terminal comparison beyond 20 million, the backward calculation gives 49867709244 and the forward calculation gives 49867417252. Even rounding the adjusted price up to its budget leaves a positive gap
$$
96200000000000-96150000000000-49867709244=132290756.
$$
Thus the total loss is smaller than the initial mass, contradicting the loss identity. Applying the result to an irredundant subcover and using [incidence](PrimePowers.lean) gives $1+\sum_{11\le p\le59,\ p\text{ prime}}(p-1)=411$ moduli.

## Reproduction

~~~sh
python3 density.py
python3 SplitCheck.py
g++ -std=c++17 -O3 -DEARLY_TWELVE Twelve.cpp -o /tmp/ep273-twelve-positions
/tmp/ep273-twelve-positions > /tmp/twelve.log
python3 ThirteenCheck.py /tmp/twelve.log
bash check.sh
~~~

[Thirteen.lean](Thirteen.lean) checks the 4096-code partition, the contradiction under the joint loss comparison and the count given the rank. [ThirteenCheck.py](ThirteenCheck.py) checks the interval conversion against the Lean data, computes all ten credits by exact rational arithmetic and evaluates the tail in both directions. The smooth enumeration, transition to the aligned majorant and numerical prices remain external to Lean.
