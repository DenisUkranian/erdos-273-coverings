# Two arbitrary primes above seven

**Computer-assisted theorem.** Fix any two distinct primes $p,q>7$. Every finite family of distinct admissible moduli supported on $2,3,5,7,p,q$ misses **more than $1/8000$** of the integers. There are no restrictions on the residues or exponents. In particular, in any proposed cover, the moduli with a prime divisor outside these six primes have to cover at least this much. The estimate uses only the [smooth lower bound proved in Lean](Smooth20.lean).

## A product bound

Work over the holes in the smooth coordinates. For a fixed smooth point $x$, first remove the classes with just one extra prime. Let $A_p(x)$ be the sum of $p^{-j}$ over these classes of modulus $2dp^j$ whose smooth condition holds at $x$. The surviving fraction at $p$ is at least $(1-A_p(x))_+$. Here $d$ is 7-smooth and $j\ge1$. For a cap $c_p\ge1$, put total mass equal to the smaller of one and $c_p$ times the surviving fraction, uniformly on the surviving residues. The loss is at most
$$
(c_p A_p(x)-(c_p-1))_+ .
$$
Repeat independently for each prime. The mass lost from their product is at most the sum of these losses. A remaining class of modulus $m$ costs at most $\prod_{p\mid m,\ p>7} c_p/m$ after averaging over the original smooth period. Indeed each restricted coordinate has density at most $c_p$ relative to uniform, and other coordinates have mass at most one. A point still missed costs at most the product of all caps times its ordinary density.

These assertions apply to any finite number of extra coordinates. [Independent.lean](Independent.lean) and [ProductGap.lean](ProductGap.lean) prove the product inequality by induction. An axis of length $P$ can use unit $100P$ and cap $100c_p$. In particular a label fixing no residue on an axis pays at most its unit factor. The induction permits arbitrary allowed sets at each smooth root.

## Exact charges for two coordinates

Let $U$ be the original missed density for the smooth classes and $V$ the final missed density. Let $B_p$ bound the mean positive part at $p$ over all smooth points and $B_{pq}$ the price of classes containing both primes. The preceding argument gives
$$
U\le B_p+B_q+B_{pq}+c_pc_q V.
$$

Use caps $1.96$ at 11, $1.71$ at 13, $1.8$ at primes from 17 through 97, and one thereafter. A single prime has an unfiltered reciprocal sum at most $F(p)=35/(16(p-1))$, by summing $1/(2dp^j)$. For both primes the unfiltered bound is $F(p)/(q-1)$.

**Single-prime price.** Align the smooth conditions for the positive part as in [the rearrangement proof](NINE.md#aligning-the-earlier-coordinates). The mandatory parity gives mass $1/2$. After removing it the aligned atom $t$, a positive 7-smooth number, has mass $4/(35t)$. The aligned load is the sum of $p^{-j}$ over $d\mid t$ and $j\ge1$ for the enlarged list of labels.

Use $H=3000000$ for 11 and 13 and $H=10000$ for the other primes below 101. For $d\le H$, $j\le4$, reject a label only when $2dp^j+1$ has a proper divisor among the odd integers through 97 or fails the base-two Fermat test. If $R$ is the sum of the rejected reciprocals and $z_t$ is the surviving load with $j\le4$, an upper bound is
$$
 B_p=c_p(F(p)-R)-\sum_{t\le H}\frac4{35t}\min(c_p z_t,c_p-1).
$$
The sum is over 7-smooth $t$. This follows from $(u-v)_+=u-\min(u,v)$ for the enlarged load, keeping only part of the deduction. All higher powers are paid for. For $p\ge101$ use $B_p=F(101)$.

**Two-prime price.** Start with $c_pc_q F(p)/(q-1)$ for $p<q$. If both primes are below 101 and this would bring the total to at least $0.049$, use the same tests to remove composite successors of $2dp^iq^j$ with $dp^{i-1}q^{j-1}\le H$ and $i,j\ge1$. Take $H=3000000$ for $(11,13)$ and $10000$ otherwise. There are seven such pairs. If $q\ge101$, replace it by 101 in the unfiltered bound. For two primes above 100 use 101 twice in that bound.

**Comparison.** Round each price up to units of $10^{-12}$. The exceptional pair $(11,13)$ gives
$$
20535673997+14198109172+15017877754=49751660923.
$$
Its cap product is $3.3516$. The other 209 pairs below 101 and the 22 cases with a larger prime have sum at most $49000000000$ and cap product at most $3.528$. In either case
$$
B_p+B_q+B_{pq}+c_pc_q/8000<88506643/1764000000\le U.
$$
This proves the result. The smallest slack exceeds $3222977/10^{12}$.

## Verification

Run `python3 TwoAxes.py` and `bash check.sh`. The first calculation uses exact fractions. The general product estimate, smooth lower bound and both final comparisons are kernel checked. The translation from congruence classes to the product, application of alignment and numerical prices are external. This argument uses no historical profile or loss table.
