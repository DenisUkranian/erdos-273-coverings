import OuterActualNormalization273

namespace EP273.CliqueLLL
open EP273.Reduction
set_option autoImplicit false
set_option maxHeartbeats 200000

/-- Strict comparison of nonnegative integer-weighted finite sums gives
one positive-weight point with strict local comparison. Denominators may
be cleared independently as long as the two sums use the same weight. -/
theorem weighted_strict_witness (rows : List Nat) (w loss cap : Nat → Nat)
    (h : nsum (fun n => w n * loss n) rows <
      nsum (fun n => w n * cap n) rows) :
    ∃ n∈rows, 0 < w n ∧ loss n < cap n := by
  apply Classical.byContradiction
  intro hn
  have hle : ∀ n∈rows, w n * cap n ≤ w n * loss n := by
    intro n hn'
    by_cases hw : w n = 0
    · simp [hw]
    · have hnot : ¬ loss n < cap n := fun hs =>
        hn ⟨n,hn',Nat.pos_of_ne_zero hw,hs⟩
      exact Nat.mul_le_mul_left _ (Nat.le_of_not_gt hnot)
  have sum_mono : ∀ ys : List Nat, (∀ n∈ys, w n * cap n ≤ w n * loss n) →
      nsum (fun n => w n * cap n) ys ≤ nsum (fun n => w n * loss n) ys := by
    intro ys
    induction ys with
    | nil => simp [nsum]
    | cons x xs ih =>
      intro hmono
      simp only [nsum,List.map_cons,List.sum_cons]
      exact Nat.add_le_add (hmono x (by simp)) (ih (fun n hn => hmono n (by simp [hn])))
  have hsum := sum_mono rows hle
  omega

/-- The original inner coordinate product supplies the finite set of
representatives. Positive weights may only be assigned to actual
survivors, and the same representative must have a strict outer bound. -/
structure InnerWeightedBudget (xs : List Class) (coords inner : List Nat) where
  w : Nat → Nat
  loss : Nat → Nat
  cap : Nat → Nat
  support : ∀ n < prodNat inner, 0 < w n →
    ∀ a∈xs, a.modulus ∣ prodNat inner → ¬ Hits a n
  average : nsum (fun n => w n * loss n) (List.range (prodNat inner)) <
    nsum (fun n => w n * cap n) (List.range (prodNat inner))
  realize : ∀ n < prodNat inner, 0 < w n → loss n < cap n →
    ∃ S : CanonicalPriceSeed xs,
      S.coords = coords ∧ S.dim = (fun d => d) ∧
      S.fixed = innerPointSlots inner n ∧ Nonempty S.StrictBudget

theorem InnerWeightedBudget.selection {xs : List Class} {coords inner : List Nat}
    (B : InnerWeightedBudget xs coords inner) :
    ∃ n < prodNat inner,
      (∀ a∈xs, a.modulus∣prodNat inner → ¬ Hits a n) ∧
      ∃ S : CanonicalPriceSeed xs,
        S.coords=coords ∧ S.dim=(fun d=>d) ∧
        S.fixed=innerPointSlots inner n ∧ Nonempty S.StrictBudget := by
  obtain ⟨n,hn,hw,hs⟩ := weighted_strict_witness _ _ _ _ B.average
  have hlt := List.mem_range.mp hn
  exact ⟨n,hlt,B.support n hlt hw,B.realize n hlt hw hs⟩

/-- Explicit common-survivor integration: no independent pointwise
existence claims are combined, and no representative of an already
uncovered full-period integer is selected by the constructor. -/
def WeightedCutObligation (cut : Nat) : Prop :=
  ∀ xs : List Class, Legal xs →
    ∀ coords inner : List Nat, ExactCutAxes xs cut coords inner →
      Nonempty (InnerWeightedBudget xs coords inner)

theorem weighted_cut_implies_normalized (cut : Nat) (H : WeightedCutObligation cut) :
    CutNormalizedNumericObligation cut := by
  intro xs hl coords inner haxes
  obtain ⟨B⟩ := H xs hl coords inner haxes
  obtain ⟨n,_,havoid,S,hcoords,hdim,hfixed,hbudget⟩ := B.selection
  exact ⟨n,havoid,S,hcoords,hdim,hfixed,hbudget⟩

theorem original_from_weighted_cut29 (H : WeightedCutObligation 29) :
    ∀ xs : List Class, Legal xs → ¬ IntCover xs :=
  original_from_normalized_cut 29 (weighted_cut_implies_normalized 29 H)

#print axioms weighted_strict_witness
#print axioms InnerWeightedBudget.selection
#print axioms original_from_weighted_cut29
end EP273.CliqueLLL
