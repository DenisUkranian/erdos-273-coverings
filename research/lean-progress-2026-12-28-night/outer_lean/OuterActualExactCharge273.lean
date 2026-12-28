import OuterActualNormalization273

namespace EP273.CliqueLLL
open EP273.Reduction
set_option autoImplicit false
set_option maxHeartbeats 200000

/-- Numerator of the ordered first-dummy charge, including all
prefix real-weight factors. -/
def CanonicalPriceSeed.chargeNum {xs : List Class} (S : CanonicalPriceSeed xs)
    (order : List Nat) (p : Nat) : Nat :=
  min (S.L.space.weight p (S.dim p)*prod S.den (clique S.L.support p S.events))
    (coordMass S.L.space p*prod (fun e=>S.den e-S.num e) (clique S.L.support p S.events))*
    prod (realWeight S.L.space S.dim) (firstBefore p order)

/-- Denominator of the same charge, including all prefix coordinate
totals. It is positive even for coordinates not selected in the order. -/
def CanonicalPriceSeed.chargeDen {xs : List Class} (S : CanonicalPriceSeed xs)
    (order : List Nat) (p : Nat) : Nat :=
  (coordMass S.L.space p*prod (fun e=>S.den e-S.num e) (clique S.L.support p S.events))*
    prod (coordMass S.L.space) (firstBefore p order)

theorem CanonicalPriceSeed.allCoordMassPos {xs : List Class} (S : CanonicalPriceSeed xs) (p : Nat) :
    0<coordMass S.L.space p := by
  change 0<coordMass S.space p
  rw [S.coordMass_eq p]
  exact conflict_axis_total_pos (S.axis p)

theorem CanonicalPriceSeed.chargeDen_pos {xs : List Class} (S : CanonicalPriceSeed xs)
    (order : List Nat) (p : Nat) : 0<S.chargeDen order p := by
  unfold CanonicalPriceSeed.chargeDen
  exact Nat.mul_pos (Nat.mul_pos (S.allCoordMassPos p)
    (prod_pos _ _ (fun e _=>by have h:=S.hnum e; omega)))
    (prod_pos _ _ (fun q _=>S.allCoordMassPos q))

theorem member_dvd_product (f : Nat→Nat) (ps : List Nat) (p : Nat) (hp : p∈ps) :
    f p∣prod f ps := by
  induction ps with
  | nil => simp at hp
  | cons q qs ih =>
    change f p ∣ f q * prod f qs
    rcases List.mem_cons.mp hp with h|h
    · subst q
      exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih h) (Nat.dvd_mul_left _ _)

/-- The common denominator is the exact product, with no numerical
rounding or unexplained auxiliary constant. -/
def CanonicalPriceSeed.exactK {xs : List Class} (S : CanonicalPriceSeed xs) (order : List Nat) : Nat :=
  prod (S.chargeDen order) order

theorem CanonicalPriceSeed.exactK_pos {xs : List Class} (S : CanonicalPriceSeed xs) (order : List Nat) :
    0<S.exactK order := prod_pos _ _ (fun p _=>S.chargeDen_pos order p)

theorem CanonicalPriceSeed.chargeDen_dvd_exactK {xs : List Class} (S : CanonicalPriceSeed xs)
    (order : List Nat) (p : Nat) (hp : p∈order) :
    S.chargeDen order p∣S.exactK order := member_dvd_product _ _ _ hp

def CanonicalPriceSeed.exactLoss {xs : List Class} (S : CanonicalPriceSeed xs)
    (order : List Nat) (p : Nat) : Nat :=
  S.chargeNum order p*(S.exactK order/S.chargeDen order p)

theorem CanonicalPriceSeed.exactLoss_mul_den {xs : List Class} (S : CanonicalPriceSeed xs)
    (order : List Nat) (p : Nat) (hp : p∈order) :
    S.exactLoss order p*S.chargeDen order p=S.exactK order*S.chargeNum order p := by
  unfold CanonicalPriceSeed.exactLoss
  rw [Nat.mul_assoc,Nat.div_mul_cancel (S.chargeDen_dvd_exactK order p hp),Nat.mul_comm]

/-- The genuine strict first-dummy inequality, expressed only in
nonnegative integers, for the specified order. -/
def CanonicalPriceSeed.exactStrict {xs : List Class} (S : CanonicalPriceSeed xs) (order : List Nat) : Prop :=
  nsum (S.exactLoss order) order<S.exactK order

/-- The full event budgets are unchanged. The arbitrary loss and
common denominator fields are replaced by one exact inequality. -/
structure CanonicalPriceSeed.ExactBudget {xs : List Class} (S : CanonicalPriceSeed xs) where
  eventBudget : ∀ e∈S.events,
    literalEventMass S.L e*S.den e*prod S.den (conflicts (literalConflict S.L) e S.events)≤
      totalMass S.L.space S.L.space.coords*S.num e*
        prod (fun f=>S.den f-S.num f) (conflicts (literalConflict S.L) e S.events)
  order : List Nat
  orderND : order.Nodup
  orderExact : ∀ p,p∈order↔p∈S.coords
  strict : S.exactStrict order

/-- Exact charges produce the earlier certificate, with equality in
every formerly conservative scalar inequality. -/
def CanonicalPriceSeed.ExactBudget.toStrictBudget {xs : List Class}
    {S : CanonicalPriceSeed xs} (B : S.ExactBudget) : S.StrictBudget :=
  { eventBudget := B.eventBudget
    order := B.order
    orderND := B.orderND
    orderExact := B.orderExact
    K := S.exactK B.order
    loss := S.exactLoss B.order
    charge := by
      intro p hp
      have he := S.exactLoss_mul_den B.order p hp
      unfold CanonicalPriceSeed.chargeDen CanonicalPriceSeed.chargeNum at he
      simpa only [Nat.mul_assoc] using Nat.le_of_eq he.symm
    strict := B.strict }

/-- Conversely any valid rounded certificate implies the exact strict
inequality. Thus the new common-denominator formulation is equivalent
to existence of the former scalar loss certificate. -/
theorem CanonicalPriceSeed.StrictBudget.exactStrict {xs : List Class}
    {S : CanonicalPriceSeed xs} (B : S.StrictBudget) : S.exactStrict B.order := by
  let K:=S.exactK B.order
  let loss:=S.exactLoss B.order
  have hK : 0<K := S.exactK_pos _
  have hKB : 0<B.K := by have h:=B.strict; omega
  have hp : ∀ p∈B.order,B.K*loss p≤K*B.loss p := by
    intro p hmem
    have hden:=S.chargeDen_pos B.order p
    have hn : B.K*S.chargeNum B.order p≤B.loss p*S.chargeDen B.order p := by
      unfold CanonicalPriceSeed.chargeNum CanonicalPriceSeed.chargeDen
      simpa only [Nat.mul_assoc] using B.charge p hmem
    apply Nat.le_of_mul_le_mul_right _ hden
    change (B.K*loss p)*S.chargeDen B.order p ≤ (K*B.loss p)*S.chargeDen B.order p
    calc
      _ = B.K*(loss p*S.chargeDen B.order p) := by ac_rfl
      _ = B.K*(K*S.chargeNum B.order p) := by
        rw [show loss p*S.chargeDen B.order p=K*S.chargeNum B.order p from S.exactLoss_mul_den _ _ hmem]
      _ = K*(B.K*S.chargeNum B.order p) := by ac_rfl
      _ ≤ K*(B.loss p*S.chargeDen B.order p) := Nat.mul_le_mul_left _ hn
      _ = _ := by ac_rfl
  have hsum:=nsum_mono (fun p=>B.K*loss p) (fun p=>K*B.loss p) B.order hp
  rw [nsum_mul_left,nsum_mul_left] at hsum
  have hcross : B.K*nsum loss B.order<B.K*K := by
    apply Nat.lt_of_le_of_lt hsum
    have h:=Nat.mul_lt_mul_of_pos_left B.strict hK
    simpa only [Nat.mul_comm K B.K] using h
  change nsum loss B.order<K
  by_cases ht : nsum loss B.order<K
  · exact ht
  · have hle : K≤nsum loss B.order := by omega
    have hbad := Nat.mul_le_mul_left B.K hle
    omega

def CanonicalPriceSeed.StrictBudget.toExactBudget {xs : List Class}
    {S : CanonicalPriceSeed xs} (B : S.StrictBudget) : S.ExactBudget :=
  ⟨B.eventBudget,B.order,B.orderND,B.orderExact,B.exactStrict⟩

theorem CanonicalPriceSeed.exactBudget_iff {xs : List Class} (S : CanonicalPriceSeed xs) :
    Nonempty S.ExactBudget ↔ Nonempty S.StrictBudget := by
  constructor
  · rintro ⟨B⟩; exact ⟨B.toStrictBudget⟩
  · rintro ⟨B⟩; exact ⟨B.toExactBudget⟩

/-- Same actual fixed inner survivor and exact CRT geometry as before.
Only caps/prices, event budgets, and the sum of exact ordered charges
remain. There is still no assertion that these exist universally. -/
def CutExactNumericObligation (cut : Nat) : Prop :=
  ∀ xs : List Class, Legal xs →
    ∀ coords inner : List Nat, ExactCutAxes xs cut coords inner →
    ∃ n : Nat,
      (∀ a∈xs,a.modulus∣prodNat inner→¬ Hits a n) ∧
      ∃ S : CanonicalPriceSeed xs,
        S.coords=coords ∧ S.dim=(fun d=>d) ∧
        S.fixed=innerPointSlots inner n ∧ Nonempty S.ExactBudget

theorem exact_cut_iff_normalized (cut : Nat) :
    CutExactNumericObligation cut ↔ CutNormalizedNumericObligation cut := by
  constructor
  · intro H xs hl coords inner ha
    obtain ⟨n,hn,S,hc,hd,hf,B⟩ := H xs hl coords inner ha
    exact ⟨n,hn,S,hc,hd,hf,S.exactBudget_iff.mp B⟩
  · intro H xs hl coords inner ha
    obtain ⟨n,hn,S,hc,hd,hf,B⟩ := H xs hl coords inner ha
    exact ⟨n,hn,S,hc,hd,hf,S.exactBudget_iff.mpr B⟩

theorem original_from_exact_cut (cut : Nat) (H : CutExactNumericObligation cut) :
    ∀ xs : List Class, Legal xs→¬ IntCover xs :=
  original_from_normalized_cut cut ((exact_cut_iff_normalized cut).mp H)

#print axioms CanonicalPriceSeed.chargeDen_pos
#print axioms CanonicalPriceSeed.exactLoss_mul_den
#print axioms CanonicalPriceSeed.ExactBudget.toStrictBudget
#print axioms CanonicalPriceSeed.StrictBudget.exactStrict
#print axioms CanonicalPriceSeed.exactBudget_iff
#print axioms exact_cut_iff_normalized
#print axioms original_from_exact_cut
end EP273.CliqueLLL
