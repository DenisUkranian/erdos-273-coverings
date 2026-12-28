import OuterActualExactCharge273
import OuterInnerWeightedSelection273

namespace EP273.CliqueLLL
open EP273.Reduction
set_option autoImplicit false
set_option maxHeartbeats 400000

/-- Rowwise exact prices and order, for every positive-weight genuine
inner survivor. The input weights are the original inner measure, not
weights chosen independently after looking at the exterior loss. -/
structure ExactInnerRows (xs : List Class) (coords inner : List Nat) where
  w : Nat → Nat
  seed : Nat → CanonicalPriceSeed xs
  order : Nat → List Nat
  support : ∀ n < prodNat inner, 0 < w n →
    ∀ a∈xs, a.modulus ∣ prodNat inner → ¬ Hits a n
  seedCoords : ∀ n, (seed n).coords=coords
  seedDim : ∀ n, (seed n).dim=(fun d=>d)
  seedFixed : ∀ n, (seed n).fixed=innerPointSlots inner n
  orderND : ∀ n, (order n).Nodup
  orderExact : ∀ n p,p∈order n↔p∈(seed n).coords
  eventBudget : ∀ n < prodNat inner, 0 < w n →
    ∀ e∈(seed n).events,
      literalEventMass (seed n).L e*(seed n).den e*
        prod (seed n).den (conflicts (literalConflict (seed n).L) e (seed n).events)≤
      totalMass (seed n).L.space (seed n).L.space.coords*(seed n).num e*
        prod (fun f=>(seed n).den f-(seed n).num f)
          (conflicts (literalConflict (seed n).L) e (seed n).events)

variable {xs : List Class} {coords inner : List Nat}

def ExactInnerRows.rows (_ : ExactInnerRows xs coords inner) :=
  List.range (prodNat inner)

def ExactInnerRows.rowK (R : ExactInnerRows xs coords inner) (n : Nat) :=
  (R.seed n).exactK (R.order n)

def ExactInnerRows.rowLoss (R : ExactInnerRows xs coords inner) (n : Nat) :=
  nsum ((R.seed n).exactLoss (R.order n)) (R.order n)

def ExactInnerRows.commonK (R : ExactInnerRows xs coords inner) :=
  prod R.rowK R.rows

theorem ExactInnerRows.rowKPos (R : ExactInnerRows xs coords inner) (n : Nat) :
    0<R.rowK n := (R.seed n).exactK_pos _

theorem ExactInnerRows.commonKPos (R : ExactInnerRows xs coords inner) :
    0<R.commonK := prod_pos _ _ (fun n _=>R.rowKPos n)

theorem ExactInnerRows.rowKDvd (R : ExactInnerRows xs coords inner)
    (n : Nat) (hn : n∈R.rows) : R.rowK n∣R.commonK :=
  member_dvd_product R.rowK R.rows n hn

def ExactInnerRows.clearedWeight (R : ExactInnerRows xs coords inner) (n : Nat) :=
  R.w n*(R.commonK/R.rowK n)

theorem ExactInnerRows.clearedWeight_cap (R : ExactInnerRows xs coords inner)
    (n : Nat) (hn : n∈R.rows) :
    R.clearedWeight n * R.rowK n = R.w n*R.commonK := by
  unfold ExactInnerRows.clearedWeight
  rw [Nat.mul_assoc,Nat.div_mul_cancel (R.rowKDvd n hn)]

theorem ExactInnerRows.clearedWeight_total (R : ExactInnerRows xs coords inner) :
    nsum (fun n=>R.clearedWeight n*R.rowK n) R.rows =
      R.commonK*nsum R.w R.rows := by
  rw [← nsum_mul_left]
  unfold nsum
  apply congrArg List.sum
  apply List.map_congr_left
  intro n hn
  rw [R.clearedWeight_cap n hn,Nat.mul_comm]

/-- Exact weighted average of the rational row costs with a common
denominator. This is a universal proof obligation, not a proved
numerical bound for arbitrary mixed families. -/
def ExactInnerRows.StrictAverage (R : ExactInnerRows xs coords inner) : Prop :=
  nsum (fun n=>R.clearedWeight n*R.rowLoss n) R.rows <
    R.commonK*nsum R.w R.rows

theorem ExactInnerRows.selection (R : ExactInnerRows xs coords inner)
    (H : R.StrictAverage) :
    ∃ n < prodNat inner,
      (∀ a∈xs, a.modulus∣prodNat inner → ¬ Hits a n) ∧
      ∃ S : CanonicalPriceSeed xs,
        S.coords=coords ∧ S.dim=(fun d=>d) ∧
        S.fixed=innerPointSlots inner n ∧ Nonempty S.ExactBudget := by
  unfold ExactInnerRows.StrictAverage at H
  rw [← R.clearedWeight_total] at H
  obtain ⟨n,hn,hw,hs⟩ := weighted_strict_witness _ _ _ _ H
  have hlt : n<prodNat inner := List.mem_range.mp hn
  have hw' : 0<R.w n := by
    by_cases h0 : R.w n=0
    · simp [ExactInnerRows.clearedWeight,h0] at hw
    · exact Nat.pos_of_ne_zero h0
  let B : (R.seed n).ExactBudget :=
    ⟨R.eventBudget n hlt hw', R.order n, R.orderND n, R.orderExact n, hs⟩
  exact ⟨n,hlt,R.support n hlt hw',R.seed n,R.seedCoords n,
    R.seedDim n,R.seedFixed n,⟨B⟩⟩

def ExactAverageCutObligation (cut : Nat) : Prop :=
  ∀ xs : List Class, Legal xs →
    ∀ coords inner : List Nat, ExactCutAxes xs cut coords inner →
      ∃ R : ExactInnerRows xs coords inner, R.StrictAverage

theorem exact_average_cut_implies_exact (cut : Nat) (H : ExactAverageCutObligation cut) :
    CutExactNumericObligation cut := by
  intro xs hl coords inner haxes
  obtain ⟨R,hr⟩ := H xs hl coords inner haxes
  obtain ⟨n,_,havoid,S,hcoords,hdim,hfixed,hbudget⟩ := R.selection hr
  exact ⟨n,havoid,S,hcoords,hdim,hfixed,hbudget⟩

theorem original_from_exact_average_cut29 (H : ExactAverageCutObligation 29) :
    ∀ xs : List Class, Legal xs → ¬ IntCover xs :=
  original_from_exact_cut 29 (exact_average_cut_implies_exact 29 H)

#print axioms ExactInnerRows.clearedWeight_total
#print axioms ExactInnerRows.selection
#print axioms original_from_exact_average_cut29
end EP273.CliqueLLL
