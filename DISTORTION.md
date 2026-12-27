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

## One upper bound independent of every residue choice

At step $i$ write $P=L_{i-1}$, $g_m=\gcd(P,m)$ and $w_m=g_m/m$ for its moduli. Put
$$
R_i(d)=\frac1d\prod_{j<i:\ \gcd(L_j,d)>\gcd(L_{j-1},d)}\frac{A_j}{B_j}.
$$

For $A_i>B_i$ the **absolute** loss at this step is at most
$$
\frac{A_i^2}{4B_i(A_i-B_i)}
\sum_{m,n\in\mathcal M_i}w_m w_n R_i(\operatorname{lcm}(g_m,g_n)).
$$

Indeed, expand the square of the projected load. Each ordered pair tests an intersection contained in a single residue class modulo the indicated least common multiple, or an empty set. Apply the cylinder bound to that intersection. This proof uses the actual measure after all earlier steps. For the optional case $A_i=B_i$ one may instead use $k\le k^2$ for the integer load $k$ and replace the displayed prefactor by $q_i$.

[Pairs.lean](Pairs.lean) proves the second moment estimate. [Budget.lean](Budget.lean) adds the step bounds over arbitrary finite lists with integer rounding down in the scaled units. [ProfileBudget.lean](ProfileBudget.lean) proves that a cover starting with an admissible 7-smooth family on the specified common period $L$ must have budget at least $0.0334745\,L\prod_i D_i$. This bound has no residue inputs. [The stronger comparison](Cover20.lean) increases the universal coefficient to $88506643/1764000000$. On each of the five outer profiles the earlier proof already gives $12/125$.

**Example.** Take $L=5040\cdot10^7$, one step of size 11 with cap $3/2$, and only the moduli $22,66,88,198,330,352,396,462$. [Example.lean](Example.lean) checks that the normalized budget lies strictly between 0.023 and 0.024. The new universal threshold rules out completing the smooth part with this step alone. Larger lists can exceed the threshold. A large upper bound gives no lower bound on actual loss.

## The exact remaining target

Fix an initial period $L$, initial labels $H$, a set $J$ of additional moduli dividing $L$, and any legal tail schedule. Let $A$ be the residues missed by $H$. Compute the tail alone on each $x\\in A$. Write $D$ for its common scale, $e_x$ for its loss and $b_x=D-e_x$.

[The fibre theorem](Fibre.lean) proves that $b_x>0$ exactly when the tail misses some integer on $x+L\\mathbb N$. Conservation gives the identity by induction, and every surviving child receives positive mass. Hence a cover is equivalent to covering the finite target $\\{x\\in A:b_x>0\\}$ by $J$. In particular that target does not depend on the choice of positive legal caps.

For arbitrary root prices $0\\le w_x\\le W$, charge each modulus $m\\in J$ the sum $f_m$ of $w_x b_x$ at its hits in $A$, ignoring a hit whenever any designated smaller member of $J$ also hits there. Every target point is charged at least once by its smallest hitting modulus. All smaller members may be designated, in which case each point is charged exactly once.

Let $r$ be a nonnegative integer. Any $m$ with $f_m>r$ satisfies $m\\le WDL/(r+1)$ since there are only $L/m$ points in its class. Given a finite pool $P$ containing all such labels and upper bounds $c_m\\ge f_m$ on them, a cover requires
$$
D\\sum_{x\\in A} w_x \\le
\\sum_{x\\in A} w_x e_x + |J|r + \\sum_{m\\in P}(c_m-r)_+ .
$$
Indeed, sum the charges and use $f_m\\le r+(f_m-r)_+$. [Packing](Packing.lean) proves the threshold argument and [Weighted](Weighted.lean) proves the signed implication with the automatic cutoff. These are uniform necessary conditions. A numerical choice of prices that rules out every placement is still missing.
