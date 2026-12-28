# Analytical avoidance in dense product spaces

[Return to overview](README.md) · [Lean verification](VERIFICATION.md)

This note gives a sufficient condition for avoiding a family of forbidden boxes. Its application to the full covering problem remains open.

## Two-coordinate look-ahead

Consider two CRT axes of positive sizes $q,r$. Let $x$ bound the number of
rows blocked by first-axis-only cylinders, $y$ bound the number of
columns blocked uniformly by second-axis-only cylinders, and $Z$ bound
the sum, over rows, of the additional mixed blocked-column counts.
There is no restriction on overlap, number of mixed cylinders, or
prime-power exponents.

If

$$
3rx+3qy+9Z\le qr,
$$

at least $2q/3$ rows can be retained, each containing at least $2r/3$
unblocked columns. The first coordinate may be chosen after examining
the constraints on the second. Uniform choices among those retained
values preserve conditional density caps of $3/2$ **without loss of
the parent mass**.

For $q,r>0$, the budget implies $3x\le q$ and $3y\le r$ by dropping the other nonnegative terms. These are the two separate bounds used in [`fullBlock`](DenseBlock.lean#L96-L104). The [column estimate](DenseBlock.lean#L116-L118) gives the second retained fraction.

## General conditional potential

For a discard fraction $0\le t/K<1$ with $K>0$, let $A,C,M$ be the nonnegative contributions from independent, singleton and mixed cylinders. Assume $A+C+M\le D$ with $D>0$. If $x$
is the number of forbidden rows and $b(i)$ is the residual mixed
potential on row $i$, assume

$$
KD x\le tqC,\qquad K\sum_i b(i)\le tqM.
$$

At least $(1-t/K)q$ rows survive and every retained row satisfies
$A+b(i)\le D$. Hence uniform choice of a good row has conditional
density cap $K/(K-t)$. The result includes zero charges and the case
$A=D$.

[Budget propagation](DensePotential.lean) proves the estimate by
counting strict overloads and multiplying nonnegative inequalities.
[Actual cylinder lists](DenseCylinders.lean) establish its hypotheses
using a row-union bound and an exact double-sum identity. Different
events need not be independent or disjoint.

## Arbitrary finite dimension

[FiniteProducts.lean](FiniteProducts.lean) defines forbidden boxes
inductively. The [avoidance theorem](FiniteProducts.lean#L205-L209) assumes that every coordinate set is nonempty and every forbidden box constrains at least one coordinate (`b.isFree = false`). This last hypothesis matters. A box with no constraints covers the whole product at normalized cost one.

For a box that constrains $k$ coordinates, multiply its uniform volume fraction by $3^k$. Lean uses [integer costs](FiniteProducts.lean#L19-L27) obtained by multiplying by the volume of the entire product. The first three theorems describe the budget threshold. The last computes the cost under exact width assumptions.

- [`avoid`](FiniteProducts.lean#L205-L209) gives a point outside all boxes if the normalized costs sum to at most one.
- [`capTree`](FiniteProducts.lean#L255-L259) retains at least two-thirds of the next coordinate values at every surviving prefix under the same budget.
- [`coveringOverBudget`](FiniteProducts.lean#L315-L320) implies that a covering has total normalized cost strictly greater than one.
- [`exactWidthCost`](FiniteProducts.lean#L300-L301) gives normalized cost $3^k/m$ when each constrained axis of size $q$ has exactly $q/d$ matches and $m$ is the product of the factors $d$.

The proof uses induction on the number of coordinates. Dense interactions and arbitrary finite numbers
of coordinates are allowed. The branching certificate strengthens
a mere union-bound existence assertion by preserving the
conditional-density caps needed in distortion arguments.

## Open obligation

The budget is sufficient for a loss-free block. It can fail even for eligible classes. For example, a single class modulo $6=7-1$ constrains the size-2 and size-3 axes. Its normalized cost is $3^2/6=3/2$. A uniform argument still needs a suitable choice of blocks and a bound on losses where this criterion fails.

The [verification register](STATUS.md) identifies the numerical estimates still needed for the earlier computational arguments.

Run `bash check-dense.sh` with Lean 4.19.0 to reproduce the
[axiom audit](verification/dense-axioms-20261227.log).
