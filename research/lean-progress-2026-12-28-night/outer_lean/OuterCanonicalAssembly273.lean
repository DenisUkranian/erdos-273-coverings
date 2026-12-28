import OuterCanonicalLaminar273
namespace EP273.CliqueLLL
open EP273.Reduction
set_option autoImplicit false
set_option maxHeartbeats 0

/-- Canonical literal supports inherit uniqueness from the CRT axes. -/
theorem canonical_support_nodup (xs : List Class) (L : LiteralEvents) (events : List Nat)
    (dim : Nat→Nat) (fixed : List (Nat×Nat))
    (C : CanonicalProjectionInventory xs L events dim fixed) (e : Nat) :
    (L.support e).Nodup := by
  rw [C.exactSupport e]
  exact L.coordsND.filter _

/-- Supply the numerical prices and the actual projection inventory, not
laminarity as a further hypothesis. The automatically proved support and
laminarity conditions feed the conflict-sensitive survival result. -/
def canonicalSelfConflictPrices (xs : List Class) (P : ConflictPrices)
    (dim : Nat→Nat) (fixed : List (Nat×Nat))
    (C : CanonicalProjectionInventory xs P.L P.events dim fixed)
    (hpower : ∀ p∈P.L.space.coords,∃ q k,PrimeN q ∧ dim p=q^k)
    (hevents : P.events.Nodup)
    (hbudget : ∀ e∈P.events,
      literalEventMass P.L e*P.den e*prod P.den (conflicts (literalConflict P.L) e P.events)≤
        totalMass P.L.space P.L.space.coords*P.num e*
          prod (fun f=>P.den f-P.num f) (conflicts (literalConflict P.L) e P.events)) :
    SelfConflictPrices :=
  { toConflictPrices := P
    eventND := hevents
    supportND := canonical_support_nodup xs P.L P.events dim fixed C
    laminar := canonical_projection_laminar xs P.L P.events dim fixed C hpower
    eventBudgetFull := hbudget }

/-- The final contraction can start from the exact canonical projection
inventory and certified numerical bounds. The remaining mathematical
obligation is to construct such data with strict budget for every legal
covering family. No bound on the primes, period, support multiplicity,
or number of classes is imposed in this interface. -/
structure CanonicalConflictCertificate (xs : List Class) where
  P : ConflictPrices
  dim : Nat→Nat
  fixed : List (Nat×Nat)
  inventory : CanonicalProjectionInventory xs P.L P.events dim fixed
  primePowers : ∀ p∈P.L.space.coords,∃ q k,PrimeN q ∧ dim p=q^k
  eventND : P.events.Nodup
  eventBudget : ∀ e∈P.events,
    literalEventMass P.L e*P.den e*prod P.den (conflicts (literalConflict P.L) e P.events)≤
      totalMass P.L.space P.L.space.coords*P.num e*
        prod (fun f=>P.den f-P.num f) (conflicts (literalConflict P.L) e P.events)
  coordinateOK : CoordinateOK (P.L.space.coords.map dim++fixed.map Prod.fst)
  fixedBound : ∀ t∈fixed,t.2<t.1
  realBound : ∀ p∈P.L.space.coords,∀ y∈P.L.realAtoms p,y<dim p
  dummy : Nat→Nat
  dummyMem : ∀ p∈P.L.space.coords,dummy p∈P.L.space.atoms p
  dummyNotReal : ∀ p∈P.L.space.coords,dummy p∉P.L.realAtoms p
  realOrDummy : ∀ p∈P.L.space.coords,∀ y∈P.L.space.atoms p,y∈P.L.realAtoms p ∨ y=dummy p
  order : List Nat
  orderND : order.Nodup
  orderExact : ∀ p,p∈order↔p∈P.L.space.coords
  K : Nat
  loss : Nat→Nat
  charge : ∀ p∈order,
    K*min (P.L.space.weight p (dummy p)*prod P.den (clique P.L.support p P.events))
      (coordMass P.L.space p*prod (fun e=>P.den e-P.num e) (clique P.L.support p P.events))*
      prod (realWeight P.L.space dummy) (firstBefore p order)≤
    loss p*(coordMass P.L.space p*prod (fun e=>P.den e-P.num e) (clique P.L.support p P.events))*
      prod (coordMass P.L.space) (firstBefore p order)
  strict : nsum loss order<K

def CanonicalConflictCertificate.realData {xs : List Class}
    (C : CanonicalConflictCertificate xs) : ConflictRealData :=
  { toSelfConflictPrices := canonicalSelfConflictPrices xs C.P C.dim C.fixed
      C.inventory C.primePowers C.eventND C.eventBudget
    dummy := C.dummy
    dummyMem := C.dummyMem
    dummyNotReal := C.dummyNotReal
    realOrDummy := C.realOrDummy }

/-- This composes every checked generic mathematical step, with the exact
same canonical CRT projections rather than a free localization oracle. -/
theorem canonical_conflict_certificate_excludes (xs : List Class)
    (C : CanonicalConflictCertificate xs) : ¬ IntCover xs := by
  exact original_from_canonical_conflict xs C.realData C.dim C.fixed
    C.coordinateOK C.fixedBound C.realBound C.inventory C.order C.orderND
    C.orderExact C.K C.loss C.charge C.strict

/-- Quantified target interface; the premise is explicitly still open. -/
theorem original_from_canonical_conflict_certificates
    (h : ∀ xs : List Class,Legal xs→Nonempty (CanonicalConflictCertificate xs)) :
    ∀ xs : List Class,Legal xs→¬ IntCover xs := by
  intro xs hl
  obtain ⟨C⟩:=h xs hl
  exact canonical_conflict_certificate_excludes xs C

#print axioms canonical_support_nodup
#print axioms canonical_conflict_certificate_excludes
#print axioms original_from_canonical_conflict_certificates
end EP273.CliqueLLL
