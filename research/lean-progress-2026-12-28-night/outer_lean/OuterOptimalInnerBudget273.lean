import OuterExactInnerBudget273
import OuterActualOptimalOrder273

namespace EP273.CliqueLLL
open EP273.Reduction
set_option autoImplicit false
set_option maxHeartbeats 400000

/-- Uniform notation for a finite weighted sum of rational row costs,
cleared using the product of positive row denominators. -/
def ratioCommon (rows : List Nat) (D : Nat→Nat) : Nat := prod D rows

def ratioClearedWeight (rows : List Nat) (w D : Nat→Nat) (n : Nat) : Nat :=
  w n*(ratioCommon rows D/D n)

def ratioSum (rows : List Nat) (w N D : Nat→Nat) : Nat :=
  nsum (fun n=>ratioClearedWeight rows w D n*N n) rows

def ratioStrict (rows : List Nat) (w N D : Nat→Nat) : Prop :=
  ratioSum rows w N D<ratioCommon rows D*nsum w rows

theorem ratioClearedWeight_mul (rows : List Nat) (w D : Nat→Nat) (n : Nat) (hn : n∈rows) :
    ratioClearedWeight rows w D n*D n=w n*ratioCommon rows D := by
  unfold ratioClearedWeight ratioCommon
  rw [Nat.mul_assoc,Nat.div_mul_cancel (member_dvd_product D rows n hn)]

/-- A rowwise nonincrease of rational costs preserves a strict weighted
average, even with different exact common denominators. Weights are
literally the same; no replacement of the underlying inner measure. -/
theorem ratio_strict_mono (rows : List Nat) (w N D N' D' : Nat→Nat)
    (hD : ∀ n∈rows,0<D n) (hD' : ∀ n∈rows,0<D' n)
    (hrow : ∀ n∈rows,N n*D' n≤N' n*D n)
    (H : ratioStrict rows w N' D') : ratioStrict rows w N D := by
  let K:=ratioCommon rows D
  let K':=ratioCommon rows D'
  have hK:0<K := prod_pos _ _ hD
  have hK':0<K' := prod_pos _ _ hD'
  have ht : ∀ n∈rows,
    (ratioClearedWeight rows w D n*N n)*K'≤
      (ratioClearedWeight rows w D' n*N' n)*K := by
    intro n hn
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (hD n hn) (hD' n hn))
    calc
      _=(ratioClearedWeight rows w D n*D n)*K'*(N n*D' n) := by ac_rfl
      _=(w n*K)*K'*(N n*D' n) := by rw [ratioClearedWeight_mul rows w D n hn]
      _≤(w n*K)*K'*(N' n*D n) := Nat.mul_le_mul_left _ (hrow n hn)
      _=(w n*K')*K*(N' n*D n) := by ac_rfl
      _=(ratioClearedWeight rows w D' n*D' n)*K*(N' n*D n) := by rw [ratioClearedWeight_mul rows w D' n hn]
      _=_ := by ac_rfl
  have hs := nsum_mono
    (fun n=>(ratioClearedWeight rows w D n*N n)*K')
    (fun n=>(ratioClearedWeight rows w D' n*N' n)*K) rows ht
  rw [nsum_mul,nsum_mul] at hs
  change ratioSum rows w N D*K'≤ratioSum rows w N' D'*K at hs
  change ratioSum rows w N' D'<K'*nsum w rows at H
  have hcross := Nat.lt_of_le_of_lt hs (Nat.mul_lt_mul_of_pos_right H hK)
  have he:K'*nsum w rows*K=(K*nsum w rows)*K' := by ac_rfl
  rw [he] at hcross
  exact Nat.lt_of_mul_lt_mul_right hcross

/-- Same genuine inner survivor measure and same canonical price seeds
as the exact weighted-average interface. The order is no longer an
input: it is deterministically computed from the particular seed. -/
structure OptimalInnerRows (xs : List Class) (coords inner : List Nat) where
  w : Nat → Nat
  seed : Nat → CanonicalPriceSeed xs
  support : ∀ n < prodNat inner, 0 < w n →
    ∀ a∈xs, a.modulus ∣ prodNat inner → ¬ Hits a n
  seedCoords : ∀ n, (seed n).coords=coords
  seedDim : ∀ n, (seed n).dim=(fun d=>d)
  seedFixed : ∀ n, (seed n).fixed=innerPointSlots inner n
  eventBudget : ∀ n < prodNat inner, 0 < w n →
    ∀ e∈(seed n).events,
      literalEventMass (seed n).L e*(seed n).den e*
        prod (seed n).den (conflicts (literalConflict (seed n).L) e (seed n).events)≤
      totalMass (seed n).L.space (seed n).L.space.coords*(seed n).num e*
        prod (fun f=>(seed n).den f-(seed n).num f)
          (conflicts (literalConflict (seed n).L) e (seed n).events)

variable {xs : List Class} {coords inner : List Nat}

def OptimalInnerRows.rows (_ : OptimalInnerRows xs coords inner) :=
  List.range (prodNat inner)

def OptimalInnerRows.order (R : OptimalInnerRows xs coords inner) (n : Nat) :=
  (R.seed n).optimalOrder

/-- Use the smaller order-independent product denominator of the
exact recurrence, rather than the product of all prefix charge
denominators. No approximation is introduced. -/
def OptimalInnerRows.rowK (R : OptimalInnerRows xs coords inner) (n : Nat) :=
  (R.seed n).orderData.den (R.order n)

def OptimalInnerRows.rowLoss (R : OptimalInnerRows xs coords inner) (n : Nat) :=
  (R.seed n).orderData.num (R.order n)

theorem OptimalInnerRows.rowKPos (R : OptimalInnerRows xs coords inner) (n : Nat) :
    0<R.rowK n := (R.seed n).orderData.den_pos _

def OptimalInnerRows.StrictAverage (R : OptimalInnerRows xs coords inner) : Prop :=
  ratioStrict R.rows R.w R.rowLoss R.rowK

def OptimalInnerRows.toExactRows (R : OptimalInnerRows xs coords inner) : ExactInnerRows xs coords inner where
  w := R.w
  seed := R.seed
  order := R.order
  support := R.support
  seedCoords := R.seedCoords
  seedDim := R.seedDim
  seedFixed := R.seedFixed
  orderND := fun n=>(R.seed n).optimalOrder_nd
  orderExact := fun n=>(R.seed n).optimalOrder_exact
  eventBudget := R.eventBudget

theorem ExactInnerRows.strictAverage_eq_ratio (R : ExactInnerRows xs coords inner) :
    R.StrictAverage = ratioStrict R.rows R.w R.rowLoss R.rowK := rfl

theorem OptimalInnerRows.rowRatioExact (R : OptimalInnerRows xs coords inner) (n : Nat) :
    R.rowLoss n*R.toExactRows.rowK n=R.toExactRows.rowLoss n*R.rowK n :=
  (R.seed n).orderNum_exact _ (R.seed n).optimalOrder_nd

/-- The optimized recurrence average equals the earlier exact average
when evaluated in the same deterministic order; the different cleared
denominators do not change the strict criterion. -/
theorem OptimalInnerRows.average_iff_exact (R : OptimalInnerRows xs coords inner) :
    R.StrictAverage ↔ R.toExactRows.StrictAverage := by
  rw [R.toExactRows.strictAverage_eq_ratio]
  change ratioStrict R.rows R.w R.rowLoss R.rowK ↔
    ratioStrict R.rows R.w R.toExactRows.rowLoss R.toExactRows.rowK
  constructor
  · exact ratio_strict_mono R.rows R.w _ _ _ _
      (fun n _=>R.toExactRows.rowKPos n) (fun n _=>R.rowKPos n)
      (fun n _=>Nat.le_of_eq (R.rowRatioExact n).symm)
  · exact ratio_strict_mono R.rows R.w _ _ _ _
      (fun n _=>R.rowKPos n) (fun n _=>R.toExactRows.rowKPos n)
      (fun n _=>Nat.le_of_eq (R.rowRatioExact n))

/-- The existing exact weighted-selection theorem can be used without
an independently chosen row or order. -/
theorem OptimalInnerRows.selection (R : OptimalInnerRows xs coords inner) (H : R.StrictAverage) :
    ∃ n<prodNat inner,
      (∀ a∈xs,a.modulus∣prodNat inner→¬ Hits a n) ∧
      ∃ S : CanonicalPriceSeed xs,
        S.coords=coords ∧ S.dim=(fun d=>d) ∧
        S.fixed=innerPointSlots inner n ∧ Nonempty S.OptimalBudget := by
  obtain ⟨n,hn,ha,S,hc,hd,hf,B⟩ := R.toExactRows.selection (R.average_iff_exact.mp H)
  exact ⟨n,hn,ha,S,hc,hd,hf,S.optimalBudget_iff.mpr B⟩

/-- Discard an arbitrary order from a prior exact weighted certificate,
preserving all row weights, seeds and budget conditions. -/
def ExactInnerRows.toOptimalRows (R : ExactInnerRows xs coords inner) : OptimalInnerRows xs coords inner where
  w := R.w
  seed := R.seed
  support := R.support
  seedCoords := R.seedCoords
  seedDim := R.seedDim
  seedFixed := R.seedFixed
  eventBudget := R.eventBudget

theorem ExactInnerRows.rowOptimal (R : ExactInnerRows xs coords inner) (n : Nat) :
    R.toOptimalRows.rowLoss n*R.rowK n≤R.rowLoss n*R.toOptimalRows.rowK n := by
  let S:=R.seed n
  have hp:=perm_nodup_same_mem S.coords (R.order n) S.coordsND (R.orderND n)
    (fun p=>(R.orderExact n p).symm)
  have hm:=S.orderData.optimalOrder_minimal S.coords (R.order n) hp
  have hd:=S.orderData.den_perm (R.order n) S.optimalOrder
    (hp.symm.trans S.optimalOrder_perm.symm)
  have he:=S.orderNum_exact (R.order n) (R.orderND n)
  change S.orderData.num S.optimalOrder*S.exactK (R.order n)≤
    nsum (S.exactLoss (R.order n)) (R.order n)*S.orderData.den S.optimalOrder
  calc
    _≤S.orderData.num (R.order n)*S.exactK (R.order n) := Nat.mul_le_mul_right _ hm
    _=nsum (S.exactLoss (R.order n)) (R.order n)*S.orderData.den (R.order n) := he
    _=_ := by rw [hd]

/-- Optimizing every row cannot destroy any strict weighted average
that was already established using arbitrary exact row orders. -/
theorem ExactInnerRows.strictAverage_optimal (R : ExactInnerRows xs coords inner)
    (H : R.StrictAverage) : R.toOptimalRows.StrictAverage :=
  ratio_strict_mono R.rows R.w _ _ _ _
    (fun n _=>R.toOptimalRows.rowKPos n) (fun n _=>R.rowKPos n)
    (fun n _=>R.rowOptimal n) H

/-- Universal fixed-cut numerical target with deterministic per-row
optimal ordering. The surviving inner weights, actual price seeds,
event budgets, and strict weighted numerical bound are still inputs. -/
def OptimalAverageCutObligation (cut : Nat) : Prop :=
  ∀ xs : List Class, Legal xs →
    ∀ coords inner : List Nat, ExactCutAxes xs cut coords inner →
      ∃ R : OptimalInnerRows xs coords inner, R.StrictAverage

theorem optimal_average_iff_exact (cut : Nat) :
    OptimalAverageCutObligation cut ↔ ExactAverageCutObligation cut := by
  constructor
  · intro H xs hl coords inner haxes
    obtain ⟨R,hr⟩:=H xs hl coords inner haxes
    exact ⟨R.toExactRows,R.average_iff_exact.mp hr⟩
  · intro H xs hl coords inner haxes
    obtain ⟨R,hr⟩:=H xs hl coords inner haxes
    exact ⟨R.toOptimalRows,R.strictAverage_optimal hr⟩

theorem optimal_average_cut_implies_optimal (cut : Nat) (H : OptimalAverageCutObligation cut) :
    CutOptimalNumericObligation cut := by
  intro xs hl coords inner haxes
  obtain ⟨R,hr⟩:=H xs hl coords inner haxes
  obtain ⟨n,_,ha,S,hc,hd,hf,B⟩:=R.selection hr
  exact ⟨n,ha,S,hc,hd,hf,B⟩

theorem original_from_optimal_average_cut (cut : Nat) (H : OptimalAverageCutObligation cut) :
    ∀ xs : List Class, Legal xs→¬ IntCover xs :=
  original_from_optimal_cut cut (optimal_average_cut_implies_optimal cut H)

theorem original_from_optimal_average_cut29 (H : OptimalAverageCutObligation 29) :
    ∀ xs : List Class, Legal xs→¬ IntCover xs :=
  original_from_optimal_average_cut 29 H

#print axioms ratioClearedWeight_mul
#print axioms ratio_strict_mono
#print axioms OptimalInnerRows.average_iff_exact
#print axioms OptimalInnerRows.selection
#print axioms ExactInnerRows.rowOptimal
#print axioms ExactInnerRows.strictAverage_optimal
#print axioms optimal_average_iff_exact
#print axioms original_from_optimal_average_cut29
end EP273.CliqueLLL
