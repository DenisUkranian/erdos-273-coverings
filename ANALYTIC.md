# Analytical avoidance in dense product spaces

[Return to overview](README.md) · [Lean verification](VERIFICATION.md)

The goal is an unconditional negative solution of Erdős Problem 273.
This note supplies an abstract analytical tool, not that solution.

## Two-coordinate look-ahead

Consider two CRT axes of sizes $q,r$. Let $x$ bound the number of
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

[Formal statement and proof](DenseBlock.lean), especially
`EP273.DenseBlock.fullBlock` and `columnCapacity`.

## General conditional potential

For a discard fraction $t/K<1$, write the potential at the next
coordinate as $A+C+M\le D$, with common scale $D$:
independent, singleton, and mixed cylinders, respectively. If $x$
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
inductively. In a finite product of coordinate sets, assign each
nonempty forbidden box its uniform volume fraction multiplied by 3
for every constrained coordinate. If the sum of these costs is at
most one, the code constructs an avoidance certificate:

- `avoid`: there is an assignment outside all forbidden boxes;
- `capTree`: every retained prefix has a continuation tree, with
  at least two-thirds of the next coordinate values retained at
  each node;
- `coveringOverBudget`: a covering must violate the potential
  budget;
- `exactWidthCost`: if each constrained CRT axis has exactly
  $q/d$ matching values, the box cost times its modulus equals
  total product volume times $3^k$, where $k$ is its number of
  constrained axes.

The proof is induction on the finite product, not enumeration of
its assignments. Dense interactions and arbitrary finite numbers
of coordinates are allowed. The branching certificate strengthens
a mere union-bound existence assertion by preserving the
conditional-density caps needed in distortion arguments.

## Open obligation

This is a sufficient condition for a loss-free block. It has **not**
been proved that every admissible shifted-prime family satisfies
it, even after choosing a suitable sequence of blocks. In fact the
global potential condition is deliberately conservative. The new
result identifies a reusable analytical transition; the unrestricted
mixed-configurations obstruction and the final uniform loss
comparison remain open.

The aim is to replace the older external numerical inputs with
analytic estimates as far as possible. Historical computational
results have been kept, labeled separately, rather than promoted
to unconditional Lean theorems.

Run `bash check-dense.sh` with Lean 4.19.0; see
[axiom audit](verification/dense-axioms-20261227.log).
