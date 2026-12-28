import OuterConflictCRT273

namespace EP273.CliqueLLL
open EP273.Reduction
set_option autoImplicit false
set_option maxHeartbeats 0

/-- Canonical divisor projection, for every finite choice of CRT axes. -/
def projectionDiv (a : Class) (d : Nat) : Nat := Nat.gcd a.modulus d

def fixedCompatible (a : Class) (fixed : List (Nat×Nat)) : Prop :=
  ∀ t∈fixed, t.2 % projectionDiv a t.1 = a.residue % projectionDiv a t.1

def projectionSupport (L : LiteralEvents) (dim : Nat→Nat) (a : Class) : List Nat :=
  L.space.coords.filter (fun p => decide (1 < projectionDiv a (dim p)))

theorem projectionSupport_mem (L : LiteralEvents) (dim : Nat→Nat) (a : Class) (p : Nat) :
    p∈projectionSupport L dim a ↔ p∈L.space.coords ∧ 1<projectionDiv a (dim p) := by
  simp [projectionSupport]

/-- Conditions that can be supplied by the original CRT inventory, without
any arbitrary localization premise. All classes with zero outer support
are excluded at the chosen inner point; active one-axis classes are
excluded by the pure survivors; each other active class is represented
by its exact divisor projections. No numeric budget is assumed here. -/
structure CanonicalProjectionInventory (xs : List Class) (L : LiteralEvents) (events : List Nat)
    (dim : Nat→Nat) (fixed : List (Nat×Nat)) where
  labelClass : Nat→Class
  zeroAvoid : ∀ a∈xs, fixedCompatible a fixed →
    projectionSupport L dim a ≠ []
  pureAvoid : ∀ a∈xs, fixedCompatible a fixed → ∀ p,
    projectionSupport L dim a=[p] →
    ∀ y∈L.realAtoms p,
      y % projectionDiv a (dim p) ≠ a.residue % projectionDiv a (dim p)
  mixedPresent : ∀ a∈xs, fixedCompatible a fixed →
    2 ≤ (projectionSupport L dim a).length →
    ∃ e∈events,labelClass e=a
  exactSupport : ∀ e,L.support e=projectionSupport L dim (labelClass e)
  exactCylinder : ∀ e,∀ p∈L.support e,∀ y∈L.realAtoms p,
    L.cyl e p y = decide
      (y % projectionDiv (labelClass e) (dim p) =
        (labelClass e).residue % projectionDiv (labelClass e) (dim p))

/-- The canonical arithmetic inventory discharges the earlier abstract
localization premise. In particular nothing is hidden in a callback
asserting that a whole original residue class is absent. -/
theorem canonical_projection_localized (xs : List Class) (D : ConflictRealData)
    (dim : Nat→Nat) (fixed : List (Nat×Nat))
    (C : CanonicalProjectionInventory xs D.L D.events dim fixed) :
    ConflictLocalized xs D dim fixed := by
  classical
  intro a ha
  by_cases hbad : ∃ t∈fixed,
      t.2 % projectionDiv a t.1 ≠ a.residue % projectionDiv a t.1
  · obtain ⟨t,ht,hneq⟩ := hbad
    exact Or.inl ⟨t,ht,projectionDiv a t.1,
      Nat.gcd_dvd_left _ _,Nat.gcd_dvd_right _ _,hneq⟩
  · have hc : fixedCompatible a fixed := by
      intro t ht
      by_cases he : t.2 % projectionDiv a t.1 = a.residue % projectionDiv a t.1
      · exact he
      · exact False.elim (hbad ⟨t,ht,he⟩)
    right
    cases hs : projectionSupport D.L dim a with
    | nil => exact False.elim (C.zeroAvoid a ha hc hs)
    | cons p tail =>
      cases tail with
      | nil =>
        left
        have hp : p∈projectionSupport D.L dim a := by simp [hs]
        exact ⟨p,(projectionSupport_mem _ _ _ _).mp hp |>.1,
          projectionDiv a (dim p),Nat.gcd_dvd_left _ _,Nat.gcd_dvd_right _ _,
          C.pureAvoid a ha hc p hs⟩
      | cons q more =>
        right
        have hlen : 2 ≤ (projectionSupport D.L dim a).length := by simp [hs]
        obtain ⟨e,he,hea⟩ := C.mixedPresent a ha hc hlen
        refine ⟨e,he,?_⟩
        intro r hr
        refine ⟨projectionDiv a (dim r),Nat.gcd_dvd_left _ _,Nat.gcd_dvd_right _ _,?_⟩
        intro y hy hycong
        rw [C.exactCylinder e r hr y hy,hea]
        exact decide_eq_true_eq.mpr hycong

/-- A reviewable end-to-end entry point, from literal first-dummy
certificate and canonical projection inventory to the original assertion. -/
theorem original_from_canonical_conflict (xs : List Class) (D : ConflictRealData)
    (dim : Nat→Nat) (fixed : List (Nat×Nat))
    (hCRT : CoordinateOK (D.L.space.coords.map dim++fixed.map Prod.fst))
    (hfixed : ∀ t∈fixed,t.2<t.1)
    (hreal : ∀ p∈D.L.space.coords,∀ y∈D.L.realAtoms p,y<dim p)
    (C : CanonicalProjectionInventory xs D.L D.events dim fixed)
    (order : List Nat) (orderND : order.Nodup)
    (orderExact : ∀ p,p∈order↔p∈D.L.space.coords)
    (K : Nat) (loss : Nat→Nat)
    (charge : ∀ p∈order,K*conflictDummyCap D p*prod (realWeight D.L.space D.dummy) (firstBefore p order)≤
      loss p*conflictDummyDen D p*prod (coordMass D.L.space) (firstBefore p order))
    (strict : nsum loss order<K) : ¬ IntCover xs := by
  exact conflict_original_excludes xs ⟨D,dim,fixed,hCRT,hfixed,hreal,
    canonical_projection_localized xs D dim fixed C,order,orderND,
    orderExact,K,loss,charge,strict⟩

#print axioms canonical_projection_localized
#print axioms original_from_canonical_conflict
end EP273.CliqueLLL
