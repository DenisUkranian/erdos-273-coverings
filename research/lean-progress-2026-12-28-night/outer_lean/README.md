# Conflict-sensitive lopsided caps, real survivor, and original CRT bridge

All sources compiled with Lean 4.19.0 (official commit 6caaee842e94).
The final theorems depend only on standard Lean axioms, no sorry/new
axioms. This is not an unconditional solution of EP273.

The generic lopsided induction is exact integer denominator-cleared.
Nonconflict domination for laminar cylinders is proved by literal
substitution preservation and a finite Cartesian expectation induction,
not assumed as an external probability theorem. Factor products are
assigned to a single shared disjoint witness coordinate for each
conflict. The conditional cap on every real rectangle, including
nonlaminar unions, follows by exact atom summation and Fubini.

SelfConflictPrices.eventBudgetFull allows any self-consistent event
weights strictly below 1: only the actual base event mass times the
complete conflict denominator product must satisfy the corresponding
weighted budget. It need not equal the product of original f caps;
there is no assumed monotonicity of event-weight iteration.

ConflictAxis proves the exact atomwise normalization arithmetic for
arbitrary cap weights and conflict discounts. ConflictRealData binds
the product atoms and distinct real/dummy split. The exact dummy upper
bound uses all and only incident event factors. The existing first-dummy
budget then yields a positive real survivor.

The final `conflict_original_excludes` gives `¬ IntCover xs` from an
explicit ConflictOriginalCertificate: finite literal self-consistent
weights, actual real/dummy atoms, pairwise coprime coordinate periods,
real residue bounds, any fixed inner residues, full original label
localization and a strict first-dummy common-denominator loss budget.
Localization is expressed by original modulus divisors: each original
class conflicts with a fixed inner coordinate, is removed by a real
pure-coordinate survivor restriction, or implies a supplied literal
mixed rectangle. The CRT decoder constructs an original integer and
proves it hits none of the classes. Arbitrarily large finite periods
are permitted; no cutoff or bounded multiplicity is assumed here.

Remaining open application obligation: construct such a strict source
certificate for every hypothetical legal covering family. Neither
numeric uniform closure of the residual six-prime case nor this
universal construction is asserted by the archive.

Projected-block routing extends local certificates to arbitrary mixed supports via exact CRT decoding. See PROOF_CHAIN.md. Numerical routing remains open.
