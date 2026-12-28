# Nonuniform adaptive saturated caps and iterative improvement

All source modules replayed with official Lean4.19.0, commit
6caaee842e94. No sorry/new axioms; main theorem audits use only
propext, Classical.choice, Quot.sound.

- OuterIterativeCaps273: exact cap normalization a/C -> a Z/max(C Z,G),
  monotonicity of the good integral when saturation decreases, normalized
  positive deficit monotonicity, transitivity over any finite iteration.
- OuterWeightedSat273 / OuterWeightedLiteral273: replaces the original
  uniform density bound by exact weighted atomwise saturation; arbitrary
  nonuniform real measure is allowed.
- OuterWeightedAdaptive273: exact conditional ratio, rectangle query,
  dummy charge, strict real survivor existence via sum of deficits.
- OuterWeightedRectangleCaps273: `weighted_arbitrary_rectangle` gives
  for every real rectangle, its surviving joint mass divided by the
  avoidance normalizer at most the product of the input measures
  `realPrice(A,g)/A.C`. This step is derived, not a new premise.

Application premises remain the finite literal record: actual distinct
coordinate/atom lists, nonempty event supports, real/dummy split, exact
weights and coordinate totals, actual saturation charge from partner
weights, and the arithmetic bound on each partner rectangle from its
input real-cylinder prices. No numerical source claims.

The monotonicity theorem assumes the new saturations decrease, which
follows mathematically by monotonicity of products and sums of nonnegative
cylinder prices under atomwise trim. The exact product-normalization
certificate is independent of convergence.

Addendum: `OuterIterativeLiteralMono273.iterative_literal_deficit`
now discharges the saturation-decrease premise for the full literal
system, using exact partner product weights at each round, arbitrary
common denominators and unchanged literal cylinder predicates. Its
individual subset/partner/saturated-sum monotonicity lemmas are also
proved. Finite iteration needs no convergence.
