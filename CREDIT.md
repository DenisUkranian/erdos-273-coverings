# A joint lower bound of one tenth

**Computer-assisted lemma.** In the [ordered-prime comparison](TWELVE.md), suppose the first four positions are 11, 13, 17 and 19 with caps 1.66, 1.71, 1.74 and 1.75. Write $U$ for the density left by the normalized smooth classes and $P$ for the sum of the four unmasked upper prices. If $L$ is the actual loss at these steps, then
$$
U+P-L\ge 1/10.
$$
No condition on the later primes, the exponents or the number of moduli is needed. The result concerns the **sum**. Our separate lower bound on $U$ is $481/5000$.

## Proof

As in the [density argument](DENSITY.md), complete the initial smooth list before taking the normalized representative, adding classes on unused eligible moduli if necessary. This preserves coverage in an application to a cover. The masks through 720 give 13,700 roots. The unmodified depth-26 bound gives $U\ge1/10$ on 13,680 of them in 59,020 vertices.

On the other twenty, use the same depth-44 tree and include a deduction once 28, 42, 70 and 72 have all been assigned. A branch stopped before then already reaches $1/10$ without the deduction. Let $A$ be the set of residues modulo 5040 avoiding the ten initial classes and these four more. Every initial survivor is in $A$.

For one prime $q$ at a time compress $A$ in the eight coordinates of [the earlier comparison](SPLIT.md#keeping-the-initial-mask) with the additional coordinate $x\bmod7$. As in that comparison, sorting on each line aligns all fixed digits at zero and only increases the positive-part upper estimate. All labels require the parity digit. For the even residues $x=2t$ in the compressed coordinates group the $t$ by $g=\gcd(t,2520)$. Write $N_g$ for the number of such $t$ modulo 2520 before masking.

For cap $c$ at $q$ and the aligned masses $\pi(n)$ of [the four-step estimate](THIRTEEN.md#credit-for-the-first-four-primes), set
$$
D_q(g)=\sum_{\substack{n\le10^6\\\gcd(n,2520)=g}}
\pi(n)\big(cz(n)-(c-1)\big)_+.
$$
Here $z(n)$ includes just $q^{-j}$ for $1\le j\le4$ and $d\mid n$ when $2dq^j+1$ passes the prescribed trial divisions and the base-two test. No selected term is among the rejections. These four positions have no unspecified earlier prime. Thus $z(n)$ is a lower bound for the **enlarged** load, even when a test accepts a composite. The omitted higher powers and larger atoms give nonnegative deductions. Conditional on $n$, the even coordinates are uniform in their bucket. Hence each missing $2t$ supplies a deduction of at least $D_q(g)/N_g$ from the unmasked price. This is a comparison to the same enlarged positive part used to obtain that price, before any rounding.

Round each amount down in units of $10^{-15}$. For each $q$ separately take the largest deduction from the 24 digit orders in [Credit.py](Credit.py). Sum over $q$ and round down again to units of $10^{-6}$. Using different orders is valid since each bounds the actual loss at its own step. Use this sum once on each branch, restoring the preceding target on return. The orbit reductions apply to the whole configuration, as each digit permutation transports the later residue classes as well. A representative therefore suffices even if the rounded deduction would change under a different choice of coordinates.

The twenty trees reach the adjusted target in 290,502 vertices. The largest is root 5512 with 236,445 vertices. This proves the joint inequality.

## Reproduction

Run `python3 Credit.py` with Python 3.10 or later and GNU C++17. The driver regenerates the representatives, all four rational tables and both tree computations. [Mask5040.cpp](Mask5040.cpp) is included by [Grid44.cpp](Grid44.cpp) only for this calculation. [MaskCredit.lean](MaskCredit.lean) checks the one-coordinate argument. The tree computation, derivation of the numerical prices and application of compression remain outside Lean.

## Keeping the two parities separate

**Stronger joint lemma.** For the first eight positions $11,13,17,19,23,29,31,37$ with caps $1.66,1.71,1.74,1.75,1.96,1.97,1.96,2.00$, define $P,L$ as above, now summed over all eight. Then
$$
U+P-L\ge 51/500.
$$

**Proof.** Every allowed modulus is even, so a label must choose a single parity. Compress the two sides independently, leaving the parity digit untouched. The other seven digits have the same product law on either side. In particular the odd side uses the same three high binary digits and all the same odd-prime digits as the even side. Matching the digits corresponds to changing just the parity digit in the Chinese remainder representation.

Fix one valuation atom. Let $x,y$ denote the two aligned loads multiplied by the cap, $t=c-1$ and $z$ the cap times the unmasked enlarged load. We have $x+y\le z$ because each label occurs at most once. If the bucket has $N$ cells on each side and the compressed sets have sizes $a,b$ there, let $d=\min(N-a,N-b)$. For any lower bound $r\le (z-t)_+$,
$$
a(x-t)_+ + b(y-t)_+ + dr\le N(z-t)_+.
$$
Indeed $(x-t)_++(y-t)_+\le(z-t)_+$ and both coefficients are at most $N-d$. This proves that the previous credit calculation works with $d$ missing cells. The number of missing cells may differ on the two sides. It is essential to take their minimum **within each bucket**. The two orders are fixed on the entire side for a given prime. We optimize the pair separately for each prime. [ParityCredit.lean](ParityCredit.lean) also verifies the stronger proportional deduction $( (N-a)x+(N-b)y )(z-t)_+/z$ for $z>0$, by bounding each positive part by its share of the full one.

Apply the calculation after four assigned classes, then recompute after nine, including 112 and 126 in the second mask. Of the first nine branch moduli, exactly 28, 42, 70, 72, 112, 126 divide 5040. Ignore the others for compression. Retain the larger of the two credits, counting it only once. A cached entry is keyed by all the used residues plus one, with zero reserved for an unassigned coordinate. The cache is reset at each root.

The depth-26 search reaches $0.102$ directly on 13,659 roots in 81,520 vertices. The other 41 require 343,240 vertices in total at depth 44. Root 5512 now takes 1,049 vertices. Run `python3 ParityCheck.py` to regenerate both searches and the eight price tables. [Parity5040.cpp](Parity5040.cpp) retains the separate masks. The finite searches and the use of the aligned model remain external to Lean.
