# A stronger bound by exhaustive computation

For the 25 admissible divisors of 5040 the exact minimum number of uncovered residues is **871**. All admissible 7-smooth moduli together still miss more than **5/64** of the integers. The standalone [Python calculation](smooth.py) uses integer arithmetic. Run `python3 smooth.py` with Python 3.10 or newer. This bound has a separate verification path from the Lean proof of $1/300$.

## Normalization

Add absent moduli from the pool and translate so the class for 4 is even. For $m=6,18,30$, if $m$ has even residue and $2m$ odd, extend the odd class to modulus $m$. Of the two halves of the old even class, one is covered by 4. Keep the other at modulus $2m$. Coverage can only increase.

Process $4,6,10,12,16,18,30,36,40,60$ on the two parities $x=2t+s$. Skip a placement that covers no new point, since the class can be moved on the same side to cover a free point. The program checks availability. For a new residue $r$ of $t$ modulo $m/2$, keep one representative for each vector

$$
\left(\gcd(r-a_n,\gcd(m,n)/2)\right)_n
$$

over earlier classes on the same side, with residues $a_n$ in the $t$ coordinate. For each prime, the vector records the common initial digits with every fixed residue. Two choices with these same lengths differ by permutations of unused children of the prime-power residue trees. The permutations preserve uniform counting and send every subsequent class to a class of the same modulus. This gives 13,836 forms and 13,700 distinct pairs of masks.

## Counting

Let $X$ be the surviving set modulo 720 and $H(X,d)$ its largest intersection with a single residue modulo $d$. The remaining divisors of 5040 in the pool are $R=\{72,180,240\}$ and the multiples $7d$ with $d\in D=\{4,6,10,16,18,30,40,48,60,90,144,360\}$. The Chinese remainder theorem gives the lower bound

$$
F(X,R)=7\left(|X|-\sum_{m\in R} H(X,m)\right)-\sum_{d\in D} H(X,d).
$$

Branch on the next $m\in R$. A class meeting $z$ surviving points increases this lower bound by at least $7(H(X,m)-z)$, since all other maxima can only decrease. Prune when the bound reaches 871. All leaves pass. The explicit witness in the script attains 871 by direct counting.

For every remaining admissible 7-smooth $M$ not dividing 5040, set $g=\gcd(M,720)$. Its class removes at most $gH(X,g)/(720M)$ of the original period. Sum these costs for $M=2n$ through $n=10^{10}$, rounding $g/M$ up in units of $10^{-12}$. The cost beyond the cutoff, in the same units, is at most 68,392 by subtracting the rounded-down partial sum from $\sum_n1/n=35/8$ over all 7-smooth $n$, then dividing by two. Minimizing $\max(871,F(X,R))/5040$ less these costs over the masks yields

$$
U_7\ge\frac{196892336261633}{2520000000000000}>\frac5{64}.
$$
