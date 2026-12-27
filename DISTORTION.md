# A loss identity for a whole covering

Let the initial classes have moduli dividing $L$. At each step replace $L$ by $Lq$, with $q>0$, and handle any block of moduli dividing this new period. Denote a survivor by $x$ and its children by $x+Lj$ for $0\le j<q$. With $s$ surviving children, assign each a fraction $\min(A/(Bq),1/s)$ of the parent mass, assigning nothing if $s=0$. Here $A\ge B>0$.

**Unconditional identity.** Put $D=Bq\,q!$. In units of $1/D$ the weight of each surviving child and the loss are
$$
w=\min(Aq!,\lfloor D/s\rfloor),\qquad
e=(Bq-As)_+q!.
$$
Use $w=0$ if $s=0$. Since $s$ divides $q!$ when positive, $e+sw=D$. Every uncovered initial residue in a cover must lose its whole mass. Indeed its progression is covered by the remaining classes. At each surviving child the same assertion holds for the remaining blocks, since all earlier classes are constant on that progression. Induction using the identity proves the result.

[Distortion.lean](Distortion.lean) clears all denominators with the product of the successive $D$. The sum of the losses over initial survivors then equals their number times this product. The proof has no limit on the number of blocks or their sizes.

**Quadratic estimate.** For $A>B$ and any upper bound $k$ on the number of blocked children,
$$
\frac eD\le \frac{A^2}{4B(A-B)}\left(\frac kq\right)^2.
$$
Apply $4y(x-y)_+\le x^2$ with $y=(A-B)q$ and $x=A(q-s)$. The constants are $9/8$, $49/48$ and $1$ at caps $3/2$, $7/4$ and $2$. [Moment.lean](Moment.lean) proves the estimate and its sum over the full weighted tree. A global upper bound strictly below the initial surviving mass is still needed to exclude a cover.

## Projecting a block and testing the resulting measure

Let $g=\gcd(L,m)$ for a modulus $m\mid Lq$. Its class can hit a child of $x$ only if $x\equiv a_m\pmod g$. In that case it hits at most $qg/m$ children. Two hits have indices equal modulo $m/g$, by taking the least common multiple. Summing these bounds gives the input $k$ in the quadratic estimate. [Projection.lean](Projection.lean) proves this with arbitrary common factors.

**Cylinder bound.** Let $L_i=L_{i-1}q_i$ and $g_i=\gcd(L_i,m)$ with $m\mid L_n$. Let $\mu_i$ be the mass after $i$ steps, starting with weight $1/L_0$ on each surviving root. For every residue $r$,
$$
\mu_n(x\equiv r\bmod m)\le
\frac{1}{m}\prod_{i:g_i>g_{i-1}}\frac{A_i}{B_i}.
$$

Initially the projected class has mass at most $1/g_0$. At step $i$ only parents in the previous projection can contribute. When the projection is unchanged use conservation. Otherwise at most $q_i g_{i-1}/g_i$ children contribute per parent and each inherits at most $A_i/(B_i q_i)$ of its mass. Multiply and telescope. [Cylinder.lean](Cylinder.lean) also gives the bound separately for each starting residue, so one can keep its exact initial weight. No primality or independence hypothesis is used.
