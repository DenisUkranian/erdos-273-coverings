import MaskSourceEndgame273

/-!
Enlarging the actual smooth survivor R to the literal raw mask W for
upper-bounding nonnegative stage losses. All actual stage grids,
kernel denominators and stage loss functions depend on the label family
and coordinate prefixes, not on the initial survivor weights. Thus the
density-scale comparison is exact under this enlargement. The smooth
lower bound continues to refer to R, not W.
-/
namespace EP273.Sequential
open EP273.ConditionalHinge
set_option autoImplicit false

def WeightLe (r s : State) : Prop :=
  r.xs=s.xs ∧ ∀ x∈r.xs,r.weight x≤s.weight x

theorem advance_weight_le (r s : State) (p : Stage) (h : WeightLe r s) :
    WeightLe (advance r p) (advance s p) := by
  constructor
  · unfold advance
    rw [h.1]
  · intro z hz
    unfold advance at hz
    rcases List.mem_map.mp hz with ⟨⟨x,y⟩,hy,rfl⟩
    unfold fibers at hy
    rcases List.mem_flatMap.mp hy with ⟨v,hv,hb⟩
    rcases List.mem_map.mp hb with ⟨w,_,he⟩
    have hev : v=x := congrArg Prod.fst he
    subst v
    change r.weight x*p.weight r.xs x y≤s.weight x*p.weight s.xs x y
    have hh : p.weight r.xs x y=p.weight s.xs x y := by rw [h.1]
    rw [hh]
    exact Nat.mul_le_mul_right _ (h.2 x hv)

theorem advance_charge_le (r s : State) (p : Stage) (h : WeightLe r s) :
    charge r p≤charge s p := by
  unfold charge
  have hsum : wt r.xs (fun x => r.weight x*p.charge x)≤
      wt r.xs (fun x => s.weight x*p.charge x) := by
    apply wt_mono
    intro x hx
    exact Nat.mul_le_mul_right _ (h.2 x hx)
  have hh : p.multiple r.xs=p.multiple s.xs := by rw [h.1]
  rw [hh,←h.1]
  exact Nat.mul_le_mul_left _ hsum

theorem runScale_eq_of_grid (r s : State) (ss : List Stage) (h : r.xs=s.xs) :
    runScale r ss=runScale s ss := by
  induction ss generalizing r s with
  | nil => rfl
  | cons p ss ih =>
    have he : (advance r p).xs=(advance s p).xs := by
      unfold advance
      rw [h]
    simp only [runScale,h,ih _ _ he]

theorem runCharge_weight_le (r s : State) (ss : List Stage) (h : WeightLe r s) :
    runCharge r ss≤runCharge s ss := by
  induction ss generalizing r s with
  | nil => exact Nat.le_refl _
  | cons p ss ih =>
    have hnext := advance_weight_le r s p h
    have hScale := runScale_eq_of_grid (advance r p) (advance s p) ss hnext.1
    simp only [runCharge,hScale]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (advance_charge_le r s p h))
      (ih (advance r p) (advance s p) hnext)

end EP273.Sequential

namespace EP273.Literal
open EP273.Reduction EP273.ConditionalHinge EP273.Sequential
set_option autoImplicit false

def maskOnlyBase (i : Nat) (ds : List Nat) : State where
  xs := enumVec ds
  weight := fun z => if rowGate i ds z then 1 else 0
  good := rowGate i ds

theorem masked_le_maskOnly (i : Nat) (xs : List Class) (ds : List Nat) (as : List AxisSpec) :
    WeightLe (maskedBase i xs ds as) (maskOnlyBase i ds) := by
  constructor
  · rfl
  · intro z _
    unfold maskedBase maskOnlyBase familyBase baseState
    simp only
    cases h : rowGate i ds z <;> simp [h]
    split <;> omega

/-- Use this upper charge on W instead of R in the normalized source
certificate. Both sides have exactly the same family-dependent scale. -/
theorem masked_charge_envelope (i : Nat) (xs : List Class) (ds : List Nat)
    (as : List AxisSpec) :
    runCharge (maskedBase i xs ds as) (familyStages xs ds as)≤
      runCharge (maskOnlyBase i ds) (familyStages xs ds as) ∧
    runScale (maskedBase i xs ds as) (familyStages xs ds as)=
      runScale (maskOnlyBase i ds) (familyStages xs ds as) := by
  have h := masked_le_maskOnly i xs ds as
  exact ⟨runCharge_weight_le _ _ _ h,runScale_eq_of_grid _ _ _ h.1⟩

/-- Direct 42-type source certificate: upper full cost on the known W,
but true smooth lower mass on R. The ratio form also allows a separately
paid mixed-threshold term on the actual R mass, if a separate proof of
that threshold inequality is available. -/
theorem masked_source_bound_from_W (i : Nat) (xs : List Class) (ds : List Nat)
    (as : List AxisSpec) (unit cost floor : Nat)
    (hlower : prodNat ds*floor≤unit*(maskedBase i xs ds as).total)
    (hstrict : cost<floor)
    (hupper : unit*runCharge (maskOnlyBase i ds) (familyStages xs ds as) ≤
      cost*(prodNat ds*runScale (maskOnlyBase i ds) (familyStages xs ds as))) :
    MaskedRatioCertificate i xs ds as := by
  obtain ⟨hle,hscale⟩ := masked_charge_envelope i xs ds as
  refine ⟨unit,1,1,cost,floor,by decide,by simpa using hstrict,hlower,?_⟩
  simp only [Nat.one_mul,Nat.sub_self,Nat.zero_mul,Nat.add_zero,hscale]
  exact Nat.le_trans (Nat.mul_le_mul_left _ hle) hupper

/-- Weighted smooth base profile R is exactly the literal W gate AND
the absence of every 7-smooth remaining original class. -/
theorem masked_good_smooth_exact (i : Nat) (xs : List Class)
    (rank cap den : Nat → Nat) (fs : List (Nat×Nat))
    (hf : EP273.PrimePowerCoordinates.GoodAxes fs)
    (hd : ∀ a∈xs,a.modulus∣EP273.PrimePowerCoordinates.axisProd fs)
    (h720 : 720∣prodNat (orderedSmoothDims fs)) (n : Nat) :
    (maskedBase i xs (orderedSmoothDims fs) (orderedSpecs rank cap den fs)).good
      (coordMap (orderedSmoothDims fs) n)=true ↔
    (rowWord i).testBit (n%720)=true ∧ ∀ a∈xs,IsSmooth a.modulus → ¬Hits a n := by
  let ds := orderedSmoothDims fs
  let as := orderedSpecs rank cap den fs
  have hCRT : CoordinateOK ds := frame_base_ok ds as (orderedFrame_ok rank cap den fs hf)
  change (rowGate i ds (coordMap ds n) && (familyBase xs ds as).good (coordMap ds n))=true ↔ _
  rw [rowGate_exact i ds n hCRT h720]
  simp only [Bool.and_eq_true]
  change _ ∧ baseGood (familyLabels xs ds as) as.length (coordMap ds n)=true ↔ _
  rw [base_good_smooth_exact xs rank cap den fs hf hd n]

end EP273.Literal

#print axioms EP273.Sequential.runScale_eq_of_grid
#print axioms EP273.Sequential.runCharge_weight_le
#print axioms EP273.Literal.masked_charge_envelope
#print axioms EP273.Literal.masked_source_bound_from_W
#print axioms EP273.Literal.masked_good_smooth_exact
