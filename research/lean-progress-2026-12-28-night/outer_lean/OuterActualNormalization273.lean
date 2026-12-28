import OuterCRTPeriod273
import OuterConflictNormalization273

namespace EP273.CliqueLLL
open EP273.Reduction
set_option autoImplicit false
set_option maxHeartbeats 200000

/-- Input prices and unnormalized cap weights, without reasserting
positivity of the actual product or any atomwise normalization inequality. -/
structure CanonicalPriceSeed (xs : List Class) where
  coords : List Nat
  dim : Nat → Nat
  fixed : List (Nat×Nat)
  coordsND : coords.Nodup
  a : Nat → Nat → Nat
  C : Nat → Nat
  num : Nat → Nat
  den : Nat → Nat
  hC : ∀ p, 0 < C p
  hnum : ∀ e, num e < den e

def CanonicalPriceSeed.events {xs : List Class} (S : CanonicalPriceSeed xs) :=
  actualMixedEvents xs S.coords S.dim S.fixed

def CanonicalPriceSeed.real {xs : List Class} (S : CanonicalPriceSeed xs) (p : Nat) :=
  actualPureAtoms xs S.coords S.dim S.fixed p

def CanonicalPriceSeed.bad {xs : List Class} (S : CanonicalPriceSeed xs) (p y e : Nat) : Bool :=
  (actualSupport S.coords S.dim (classAtIndex xs e)).contains p &&
  !((S.real p).contains y && decide
     (y % projectionDiv (classAtIndex xs e) (S.dim p) =
      (classAtIndex xs e).residue % projectionDiv (classAtIndex xs e) (S.dim p)))

def CanonicalPriceSeed.axis {xs : List Class} (S : CanonicalPriceSeed xs) (p : Nat) : ConflictAxis :=
  { atoms := S.real p
    events := S.events
    bad := S.bad p
    a := S.a p
    C := S.C p
    num := S.num
    den := S.den
    hC := S.hC p
    hnum := S.hnum }

def CanonicalPriceSeed.weight {xs : List Class} (S : CanonicalPriceSeed xs) (p y : Nat) : Nat :=
  if y=S.dim p then (S.axis p).dummy else (S.axis p).raw y

theorem CanonicalPriceSeed.realWeight_eq {xs : List Class} (S : CanonicalPriceSeed xs)
    (p y : Nat) (hy : y∈S.real p) : S.weight p y=(S.axis p).raw y := by
  have ht := actualPureAtoms_bound xs S.coords S.dim S.fixed p y hy
  unfold CanonicalPriceSeed.weight
  rw [if_neg (by omega : y≠S.dim p)]

def CanonicalPriceSeed.space {xs : List Class} (S : CanonicalPriceSeed xs) : ProductSpace :=
  actualProductSpace xs S.coords S.dim S.fixed S.weight

theorem CanonicalPriceSeed.coordMass_eq {xs : List Class} (S : CanonicalPriceSeed xs) (p : Nat) :
    coordMass S.space p=(S.axis p).total := by
  change nsum (S.weight p) (S.dim p :: S.real p)=_
  unfold nsum
  rw [List.map_cons,List.sum_cons]
  have hm : (List.map (S.weight p) (S.real p)).sum =
      (List.map (S.axis p).raw (S.real p)).sum := by
    apply congrArg List.sum
    exact List.map_congr_left (fun y hy=>S.realWeight_eq p y hy)
  rw [hm,show S.weight p (S.dim p)=(S.axis p).dummy by simp [CanonicalPriceSeed.weight]]
  have h := conflict_axis_total_exact (S.axis p)
  change (List.map (S.axis p).raw (S.real p)).sum+(S.axis p).dummy=(S.axis p).total at h
  rwa [Nat.add_comm]

theorem CanonicalPriceSeed.massPos {xs : List Class} (S : CanonicalPriceSeed xs) :
    0<totalMass S.space S.coords := by
  unfold totalMass
  apply prod_pos
  intro p _
  rw [S.coordMass_eq p]
  exact conflict_axis_total_pos (S.axis p)

def CanonicalPriceSeed.L {xs : List Class} (S : CanonicalPriceSeed xs) : LiteralEvents :=
  actualLiteralEvents xs S.coords S.dim S.fixed S.weight S.coordsND S.massPos

theorem CanonicalPriceSeed.badAt_eq {xs : List Class} (S : CanonicalPriceSeed xs) (p y : Nat) :
    conflictBadAt S.L S.events p y=(S.axis p).events.filter ((S.axis p).bad y) := by rfl

/-- Fixed prices manufacture the canonical nonuniform product law and
the atomwise cap automatically. Event-budget and strict real-survival
charges are deliberately not included in this constructor. -/
def CanonicalPriceSeed.prices {xs : List Class} (S : CanonicalPriceSeed xs) : ConflictPrices where
  L := S.L
  events := S.events
  num := S.num
  den := S.den
  fNum := S.a
  fDen := S.C
  numLT := S.hnum
  fDenPos := S.hC
  coordMassPos := by
    intro p _
    change 0<coordMass S.space p
    rw [S.coordMass_eq p]
    exact conflict_axis_total_pos (S.axis p)
  atomCap := by
    intro p y hy
    change y∈S.real p at hy
    rw [S.badAt_eq p y]
    change S.weight p y*S.C p*prod S.den ((S.axis p).events.filter ((S.axis p).bad y))≤
      coordMass S.space p*S.a p y*prod (fun e=>S.den e-S.num e) ((S.axis p).events.filter ((S.axis p).bad y))
    rw [S.realWeight_eq p y hy,S.coordMass_eq p]
    exact conflict_axis_atom_cap (S.axis p) y

#print axioms CanonicalPriceSeed.coordMass_eq
#print axioms CanonicalPriceSeed.massPos
#print axioms CanonicalPriceSeed.prices
end EP273.CliqueLLL

namespace EP273.CliqueLLL
open EP273.Reduction
set_option autoImplicit false
set_option maxHeartbeats 200000

/-- The only numerical requirements remaining on the normalized actual
product: the complete event budgets and the strict first-dummy sum. -/
structure CanonicalPriceSeed.StrictBudget {xs : List Class} (S : CanonicalPriceSeed xs) where
  eventBudget : ∀ e∈S.events,
    literalEventMass S.L e*S.den e*prod S.den (conflicts (literalConflict S.L) e S.events)≤
      totalMass S.L.space S.L.space.coords*S.num e*
        prod (fun f=>S.den f-S.num f) (conflicts (literalConflict S.L) e S.events)
  order : List Nat
  orderND : order.Nodup
  orderExact : ∀ p,p∈order↔p∈S.coords
  K : Nat
  loss : Nat→Nat
  charge : ∀ p∈order,
    K*min (S.L.space.weight p (S.dim p)*prod S.den (clique S.L.support p S.events))
      (coordMass S.L.space p*prod (fun e=>S.den e-S.num e) (clique S.L.support p S.events))*
      prod (realWeight S.L.space S.dim) (firstBefore p order)≤
    loss p*(coordMass S.L.space p*prod (fun e=>S.den e-S.num e) (clique S.L.support p S.events))*
      prod (coordMass S.L.space) (firstBefore p order)
  strict : nsum loss order<K

/-- Complete ActualConflictInput assembly from a price seed and
strict numeric budget. No atomCap, actual-weight positivity, literal
event identity, or dummy-mass identity is a further assumption. -/
def CanonicalPriceSeed.actualInput {xs : List Class} (S : CanonicalPriceSeed xs)
    (B : S.StrictBudget)
    (zeroAvoid : ∀ a∈xs,fixedCompatible a S.fixed→actualSupport S.coords S.dim a≠[])
    (primePowers : ∀ p∈S.coords,∃ q k,PrimeN q ∧ S.dim p=q^k)
    (coordinateOK : CoordinateOK (S.coords.map S.dim++S.fixed.map Prod.fst))
    (fixedBound : ∀ t∈S.fixed,t.2<t.1) : ActualConflictInput xs :=
  { coords := S.coords
    dim := S.dim
    fixed := S.fixed
    weight := S.weight
    coordsND := S.coordsND
    massPos := S.massPos
    zeroAvoid := zeroAvoid
    primePowers := primePowers
    coordinateOK := coordinateOK
    fixedBound := fixedBound
    P := S.prices
    literalExact := rfl
    eventsExact := rfl
    eventBudget := B.eventBudget
    order := B.order
    orderND := B.orderND
    orderExact := B.orderExact
    K := B.K
    loss := B.loss
    charge := B.charge
    strict := B.strict }

theorem CanonicalPriceSeed.normalized_excludes {xs : List Class} (S : CanonicalPriceSeed xs)
    (B : S.StrictBudget)
    (zeroAvoid : ∀ a∈xs,fixedCompatible a S.fixed→actualSupport S.coords S.dim a≠[])
    (primePowers : ∀ p∈S.coords,∃ q k,PrimeN q ∧ S.dim p=q^k)
    (coordinateOK : CoordinateOK (S.coords.map S.dim++S.fixed.map Prod.fst))
    (fixedBound : ∀ t∈S.fixed,t.2<t.1) : ¬ IntCover xs :=
  actual_conflict_input_excludes xs (S.actualInput B zeroAvoid primePowers coordinateOK fixedBound)

/-- The fixed-cut obligation now needs only an actual inner survivor,
nonuniform integer caps and prices, and the two remaining inequalities.
Every other field is generated by the previous checked constructors. -/
def CutNormalizedNumericObligation (cut : Nat) : Prop :=
  ∀ xs : List Class, Legal xs →
    ∀ coords inner : List Nat, ExactCutAxes xs cut coords inner →
    ∃ n : Nat,
      (∀ a∈xs,a.modulus∣prodNat inner→¬ Hits a n) ∧
      ∃ S : CanonicalPriceSeed xs,
        S.coords=coords ∧ S.dim=(fun d=>d) ∧
        S.fixed=innerPointSlots inner n ∧ Nonempty S.StrictBudget

theorem normalized_cut_implies_numeric (cut : Nat) (H : CutNormalizedNumericObligation cut) :
    CutNumericObligation cut := by
  intro xs hl coords inner haxes
  obtain ⟨n,hs,S,hc,hd,hf,⟨B⟩⟩ := H xs hl coords inner haxes
  obtain ⟨_,hop,_,hok,hperiod⟩ := haxes
  have hz : ∀ a∈xs,fixedCompatible a S.fixed→actualSupport S.coords S.dim a≠[] := by
    rw [hc,hd,hf]
    apply zeroAvoid_of_actual_inner_survivor xs coords inner (fun d=>d) n
    · simpa using hok
    · simpa using hperiod
    · exact hs
  have hpp : ∀ p∈S.coords,∃ q k,PrimeN q ∧ S.dim p=q^k := by
    rw [hc,hd]
    intro p hp
    obtain ⟨q,k,hq,_,_,he⟩:=hop p hp
    exact ⟨q,k,hq,he⟩
  have hcrt : CoordinateOK (S.coords.map S.dim++S.fixed.map Prod.fst) := by
    rw [hc,hd,hf]
    simpa [innerPointSlots,List.map_map,Function.comp_def] using hok
  have hb : ∀ t∈S.fixed,t.2<t.1 := by
    rw [hf]
    intro t ht
    obtain ⟨d,hd',rfl⟩:=List.mem_map.mp ht
    have hpos:=coordinateOK_member_pos inner (coordinateOK_suffix coords inner hok) d hd'
    exact Nat.mod_lt n hpos
  let A:=S.actualInput B hz hpp hcrt hb
  exact ⟨n,hs,A,hc,hd,hf⟩

theorem original_from_normalized_cut (cut : Nat) (H : CutNormalizedNumericObligation cut) :
    ∀ xs : List Class, Legal xs→¬ IntCover xs :=
  original_from_fixed_cut_numeric cut (normalized_cut_implies_numeric cut H)

#print axioms CanonicalPriceSeed.actualInput
#print axioms normalized_cut_implies_numeric
#print axioms original_from_normalized_cut
end EP273.CliqueLLL
