# Erdős Problem 273 — canonical proof chain and open obligation

**Status: OPEN. This is a formal conditional implication, not a proof
of the negative answer.** The task is to exclude finite systems of
residue classes whose moduli are pairwise distinct and of the form
`p - 1`, for primes `p ≥ 5`.

## One Lean entry point

Open `OuterCanonicalAssembly273.lean`. Its final theorem is
`EP273.CliqueLLL.original_from_canonical_conflict_certificates`:

```lean
theorem original_from_canonical_conflict_certificates
    (h : ∀ xs : List Class, Legal xs →
      Nonempty (CanonicalConflictCertificate xs)) :
    ∀ xs : List Class, Legal xs → ¬ IntCover xs
```

The hypothesis `h` is the remaining universal construction
obligation. In particular, an axiom-free proof of the implication does
not discharge its hypothesis.

## Traceable chain

| Step | Lean source or definition | Scope |
|---|---|---|
| Original covering statement | `Reduction273.lean`: `Class`, `Allowed`, `Legal`, `IntCover` | Exact statement, arbitrary finite families |
| CRT | `CRT273.lean`: `crt_list` and `coordinate_ok_of_pairwise` | Finite positive coprime coordinate periods |
| Canonical residue projection | `OuterCanonicalProjection273.lean`: `projectionDiv a dim = gcd a.modulus dim`, `canonical_projection_localized` | An exact arithmetic inventory discharges the abstract localization premise |
| Prime-power laminarity | `OuterCanonicalLaminar273.lean`: `canonical_prime_power_divisor`, `canonical_projection_laminar` | Any two actual projected cylinders are nested or disjoint, for any exponent; restricting real atoms preserves this |
| Literal finite-product bounds | `OuterFiniteProduct273.lean`, `OuterLiteralEvents273.lean`, `OuterLopProduct273.lean`, `OuterLopsidedLLL273.lean` | Exact denominator-cleared finite-product induction |
| Conflict-discounted event prices | `OuterSelfConflict273.lean`: `self_lopsided_avoid_positive`, `self_conflict_conditional_cap` | Prices may be separately certified using full conflict factors; no independence under conditioning is assumed |
| Rectangles and strict positive survival | `OuterSelfConflictArbitrary273.lean`, `OuterConflictDummy273.lean`, `OuterConflictSurvival273.lean`: `conflict_firstDummy_survival`, `conflict_good_arbitrary_cap` | Arbitrary real rectangle cap and exact ordered first-dummy budget |
| Original survivor | `OuterConflictCRT273.lean`: `conflict_survivor_uncovered`, `conflict_original_excludes` | Decode a real avoiding tuple to an actual integer |
| Canonical assembly | `OuterCanonicalAssembly273.lean`: `canonical_conflict_certificate_excludes` | Automatically proves support uniqueness, laminarity and localization from canonical projections |

No size bound on primes or period, number of supports, or multiplicity
of residues enters the generic implication. All finite event price,
atom normalization, and first-dummy inequalities are explicit
integer-valued certificate fields.

## What remains to establish the open hypothesis

1. For each original legal family, select a surviving inner point and
   prove its positive weighted mass. The existing canonical 13,700-mask
   reduction, source mass and budget computations are separate from this
   generic outer chain. They must be connected to the chosen family.
2. Build the complete actual canonical projection inventory. Zero-outer
   labels must conflict with the fixed inner point, pure labels must be
   removed by every real survivor on their single axis, and all active
   mixed labels must appear in the event list.
3. Prove the atom cap, actual event price inequalities and strict
   first-dummy budget **for every mixed family**. This is the central
   unresolved global inequality. It is not implied by a partial finite
   cutoff, a necessary Hall-deficit condition, a local Lean check, or a
   positive result restricted to components of size two.
4. Close the remaining exact numerical source inequalities in Lean and
   bind each consumed value to its actual source recurrence and
   selection. No success flag or imported numerical assumption can
   replace such a proof.

The existing `CanonicalConflictCertificate` deliberately exposes the
remaining fields. No `sorry`, additional axiom, or unconditional
theorem asserting the open hypothesis is included.

## Replay

Run `sh replay.sh` using official Lean 4.19.0 (6caaee842e94).
The script compiles each module from its source and prints the axiom
audits. The final theorem should report only `propext`,
`Classical.choice`, and `Quot.sound` (standard Lean axioms).

The three canonical bridge modules were additionally checked directly
against the earlier verified conflict package. See their logs.

## Actual-inventory extension

The additional `OuterCanonicalInventory273.lean` constructs every real
atom, mixed event index, exact support, and divisor cylinder directly
from the original list, CRT axes, and fixed inner residues. In
`ActualConflictInput.canonicalCertificate` the arbitrary inventory
premises are discharged; the numerical prices, positivity, event budget,
and strict first-dummy charge remain explicit. Its new quantified
conditional entry point is `original_from_actual_conflict_inputs`.

`OuterInnerSurvivorBridge273.lean` proves that if the complete CRT
period is a multiple of every original modulus, any original class with
empty exterior support has modulus dividing the inner period. Thus an
actual surviving inner integer (from the upstream inner mask/measure
proof) supplies the zero-exterior-support condition exactly. This does
not prove that an appropriate inner point and strict exterior budget
exist simultaneously for all legal families.

## Actual original period and fixed cutoff

`OuterCRTPeriod273.lean` proves that every legal family has a common
positive period with an exact prime-power factorization. The axes split
at any specified cutoff and retain pairwise coprimality, exact period
and original modulus divisibility. No factorization cutoff is assumed.

The strongest entry point in this package is now
`EP273.CliqueLLL.original_from_cut29_numeric`:

```lean
theorem original_from_cut29_numeric (H : CutNumericObligation 29) :
    ∀ xs : List Class, Legal xs → ¬ IntCover xs
```

By construction, `CutNumericObligation 29` requires an actual inner
survivor of the classes with all prime divisors at most 29, and an exact
strict outer certificate at that *same* survivor, using the exterior
axis split. It is not discharged by the current work. One cannot select
an already-uncovered integer by moving all exterior axes into the fixed
point; that would violate the cutoff condition unless no exterior
prime occurs. The numeric inequality must use a coherent measure on
the original inner survivors, not independent averaged claims for
different families or points.

The independent source audit confirmed that the earlier mathematical
29-smooth weighted survivor construction has positive mass
`22775667648587 / 10^15`; its complete arbitrary-family Lean binding
and the mixed-family strict budget at an actual common survivor remain
the outstanding proof obligations.

## Positive inner measure and coherent outer selection

`OuterActualNormalization273.lean` constructs the canonical nonuniform
product measure, event inventory and atom cap from a seed of integer
weights and fractional prices. The only remaining requirements on the
seed are the explicit event inequalities and strict first-dummy budget.

`OuterInnerWeightedSelection273.lean` proves the exact finite weighted
selection theorem `weighted_strict_witness`: a strict sum comparison
with nonnegative integer weights supplies a positive-weight row with
a strict pointwise comparison. Its integration theorem uses
`List.range (prodNat inner)` rather than an arbitrary set of full-period
integers. The weight must be supported on actual surviving inner
residues. The strict local inequality must supply a canonical normalized
price seed and its complete strict budget at that same residue.

The stronger conditional entry point is
`original_from_weighted_cut29 (H : WeightedCutObligation 29)`.
This leaves the universal weighted strict comparison and the local
realization of its prices explicitly open. In particular, arithmetic
prefix certificates alone do not prove either requirement. The new
lemma is an integration step, not a new numeric bound on key 63.

## Fully exact row costs and common denominator

`OuterActualExactCharge273.lean` proves equivalence of the previous
rounded loss certificate and the exact first-dummy sum. The common
denominator of an ordered row is the product of its positive coordinate
charge denominators. There are no arbitrary rounding constants.

`OuterExactInnerBudget273.lean` applies this exact row formulation to
all actual inner residue representatives. With base weights (w_n),
row costs (L_n/K_n), and (D=prod_n K_n), the new arithmetic
obligation is

[
 sum_n w_n (D/K_n)L_n < D sum_n w_n.
]

The lemma proves every (K_n) divides (D), and the right side is
exactly the correspondingly weighted sum of row denominators. Positive
weight must be supported on genuine inner survivors. The actual
canonical price event budgets must hold at every positive-weight row.
Strictness then selects one common survivor with a valid exact
certificate, and the CRT proof supplies an uncovered integer.

The final conditional theorem is
`original_from_exact_average_cut29 (H : ExactAverageCutObligation 29)`.
The universal strict average and event budgets remain **open**. This
does not assert that the proposed measure gives the required strict
bound for any family, and does not resolve the six-prime case.

## Exact critical-axis criterion (independent of LLL)

`OuterCriticalAxis273.lean` supplies a second, geometrically different
conditional route. An event is live only when each of its coordinate
gates meets the real atom domain. A real atom is clear if it belongs to
no live incident mixed event. An axis is critical when it has no clear
real atom.

The kernel proves that if every axis has a real atom and at most one
axis is critical, then the product cannot be covered by mixed events
of support rank at least two. Choose a clear atom on each noncritical
axis; any live mixed event contains at least one such coordinate.
No assumption on number or multiplicity of events is made.

Assign integer charge 2 to a pure-empty axis, 1 to a nonempty critical
axis, 0 otherwise. A covering necessarily has total charge at least 2.
The theorem `original_from_restricted_critical_average_cut29`
integrates the strict weighted average of this exact charge over
genuine inner residues. It permits actual positive-cap subsets at
each inner point and verifies that a survivor in the restricted
domains avoids every original event. It is completely independent of
the earlier first-dummy price and order inequalities.

The universal mean charge <2 remains open. In the *fully concentrated*
case where the actual live event incidence is confined to at most
seven first-level high bands per exterior axis, the external
row-coherent numerical estimate is positive. This does not justify
the same estimate on arbitrary intermediate saturation or higher
exponents, and does not yet constitute an unconditional Lean proof
of key 63. The numerical source dependency is not included here.

## Exact fixed-block and random-pivot reduction

`OuterPivotCritical273.lean` checks the full mixed-to-unary
reduction. For a chosen pivot block H and assignment y, each original
event incompatible with y is deleted; each compatible rank-zero
event invalidates the choice; each compatible rank-one event removes
the appropriate real atoms; remaining events retain exactly the
unfixed part of the original support. The extension theorem verifies
that any residual real survivor avoids every ORIGINAL event.
No event multiplicity or rank restriction is needed.

The finite choice charge is 2 for invalid pivot atoms or an internal
hit, otherwise the exact residual critical charge (empty=2,
critical=1, clear=0). A choice with charge<2 suffices. It may vary
arbitrarily with the actual inner residue.

`RandomPivotRows.choose` additionally checks arbitrary finite laws
of pivot block and assignment. It clears the possibly different
positive row denominators using a common product, without changing
the genuine base inner measure or assuming independence among event
indicators. A strict normalized expected charge<2 selects a positive
weight inner residue and positive probability valid pivot choice.
`original_from_random_pivot_cut29` is the final conditional bridge.

The required uniform upper bound on the joint charge for all legal
families is OPEN. The external k10/k12 and dense cyclic mixed examples
use explicit deduplicated unary-budget and internal-hit hypotheses.
They verify the power of this criterion on those regimes, not the
unrestricted six-prime case or the full Erdős problem.

## Rank-sensitive staged residual return under one coherent submeasure

`OuterResidualIncidence273.lean` checks the finite Fubini and incidence
count identities underlying the hybrid soft-trimming method. Each
residual event is charged once per actual selected incident axis.
If every returned event has at least r such incidences, the sum of
return weights is at most the incidence sum divided by r. Thus
rank≥2 with all axes selected gives a factor 1/2; a hybrid subset
uses r=1 unless stronger rank information is proved. No event
independence is used.

The separate rank-sensitive test chooses a rank cutoff (for the new
external study, 7). Only low-rank labels supported off the charged
subset are avoided in the base kernel. Low-rank residual events use
the incidence bound; EVERY other high-rank label is returned with
its exact mass. Both costs are evaluated under the SAME weighted
submeasure, including arbitrary correlations encoded by F, and the
base mass explicitly enforces real atoms and all pre-events. The
strict total budget supplies an actual real survivor; canonical CRT
decoding excludes the original cover.

The final conditional entry is
`original_from_rank_split_cut29 (H : RankSplitCutObligation 29)`.
This formalizes the new rank-split strategy but does not yet
establish a universally sufficient numerical budget for key 63.
The imported independent study finds that ranks ≥7 are insufficient
alone; it does not prohibit arbitrary interactions of lower ranks.

## Vertex-cover fiber completion and first-power counting

`OuterVertexCoverFiber273.lean` checks the specialized necessary
criterion when a pivot block meets enough coordinates of every
support that the remaining rank is at most one. This includes the
center of an arbitrary pair star. A valid fixed choice succeeds if
no internal event hits and every residual real leaf domain is
nonempty. Partial leaf coverage is not a completed fiber.

Exact finite Fubini decomposes the expected charge into invalid pivot,
internal hit, and FULL empty residual domain indicators; the strict
mean charge <1 supplies an actual survivor. The matching source
theorem `weighted_actual_vertex_fiber_excludes` checks original
canonical axes and the same actual inner representative.

`OuterFiberCounting273.lean` proves by a finite injection that
blocking all assigned first-power center digits times a given leaf's
pure surviving digits requires at least the product of their counts
in distinct original labels. The assigned fiber count holds
simultaneously for all leaves.

The denominator-cleared lemma `star_excess_necessary` sharpens that
count: with D the common atom-mass denominator, center mass y,
assigned mass delta_q, leaf mass l_q, center atom weight w, edge
rectangle cap V_q (denominator D²), and threshold h<D, suppose
sum(delta_q)=y, each positive delta_q≥w, and V_q≥delta_q*l_q.
Then
  D*(D-h) <= D*((D-y)_+ + sum_q (D-l_q)_+) + sum_q (V_q-h*w)_+.
The proof is exact for arbitrary nonnegative integer weights,
including pure cap masses above D. Higher powers and arbitrary
graph geometries require separate handling; no universal bound on
the right side has been proved. This is a formal source-compatible
route for the new first-power star budget, not general key63 closure.

## Internal pivot failure: heterogeneous support debit

`OuterInternalPivotDebit273.lean` gives the complementary obstruction
for pivot blocks with no internally avoiding real assignment. In that
case the internal original events must cover the full actual pure
pivot product, so the union bound costs at least that product's mass.
The proof does not normalize or assume a positive pivot measure.

The exact integer Fubini partition assigns each original internal
label to one support group; it proves aggregate group mass, not
independence of labels. For heterogeneous thresholds h_s,
  (sum_s V_s - sum_s h_s)_+ <= sum_s (V_s-h_s)_+.
The pure product lower bound follows from the coordinate denominators
and their actual pure masses via `product_deficit_upper`, including
cap masses above one. Thus `partitioned_debit_from_pure_axes`
derives the internal failure charge from actual pure-axis deficits
and certified group caps. This supports optimizing differently by
support rank and permits arbitrary multiplicity.

The uniform group-cap estimates and their coherent joint budget
remain open. Neither this lemma nor the proven necessary density of
three high axes constitutes a complete negative solution.

## Projected block routing beyond four external axes

`OuterComponentRouting273.lean` proves a general compositional route:
choose any partition of the actual outer axes, and for each mixed
rectangle select a fragment of its original support lying inside one
block. The fragment may depend on the original label and inner point.
Avoiding the projected (enlarged) rectangle inside that block avoids
the original rectangle. Independent local survivors are stitched into
one actual CRT witness. The original support can intersect arbitrarily
many blocks; it need not lie in one connected component.

The exact theorem `canonical_projected_block_excludes` decodes this
actual survivor to the original integer problem. As a special case,
if every component of a support partition of size at most K has a
local survivor on the same inner fiber, a full cover needs a larger
component. Singleton routing additionally uses the exact weighted
union of routed projections, not the sum of their individual masses.
All results permit unequal real atom weights and arbitrary multiplicity.

Application to four-axis local criteria requires a certified routing
and positive survivor for every block on the SAME actual inner fiber.
The new theorem alone does not provide the global numerical routing
budget and does not close key 63.
