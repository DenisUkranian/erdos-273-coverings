import OuterCanonicalAssembly273

namespace EP273.CliqueLLL
open EP273.Reduction
set_option autoImplicit false
set_option maxHeartbeats 0

/-- Literal decidable inner compatibility (no unbounded search). -/
def fixedOK (a : Class) (fixed : List (Nat×Nat)) : Bool :=
  fixed.all (fun t=>decide (t.2%projectionDiv a t.1=a.residue%projectionDiv a t.1))

theorem fixedOK_iff (a : Class) (fixed : List (Nat×Nat)) :
    fixedOK a fixed=true ↔ fixedCompatible a fixed := by
  simp [fixedOK,fixedCompatible,List.all_eq_true]

def actualSupport (coords : List Nat) (dim : Nat→Nat) (a : Class) : List Nat :=
  coords.filter (fun p=>decide (1<projectionDiv a (dim p)))

/-- The label index is always in the original finite list. The fallback
exists only to give a total function on Nat and is never in an event. -/
def classAtIndex (xs : List Class) (e : Nat) : Class :=
  xs[e]?.getD ⟨1,0⟩

theorem classAtIndex_of_mem (xs : List Class) (a : Class) (ha : a∈xs) :
    ∃ e<xs.length,classAtIndex xs e=a := by
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp ha
  exact ⟨i,hi,by simp [classAtIndex,List.getElem?_eq_getElem hi,he]⟩

def pureExcludes (coords : List Nat) (dim : Nat→Nat) (fixed : List (Nat×Nat))
    (a : Class) (p y : Nat) : Bool :=
  fixedOK a fixed && decide (actualSupport coords dim a=[p]) &&
    decide (y%projectionDiv a (dim p)=a.residue%projectionDiv a (dim p))

def actualPureAtoms (xs : List Class) (coords : List Nat) (dim : Nat→Nat)
    (fixed : List (Nat×Nat)) (p : Nat) : List Nat :=
  (List.range (dim p)).filter (fun y=>xs.all (fun a=> !pureExcludes coords dim fixed a p y))

theorem actualPureAtoms_bound (xs : List Class) (coords : List Nat)
    (dim : Nat→Nat) (fixed : List (Nat×Nat)) (p y : Nat)
    (hy : y∈actualPureAtoms xs coords dim fixed p) : y<dim p := by
  exact List.mem_range.mp (List.mem_filter.mp hy).1

theorem actualPureAtoms_avoid (xs : List Class) (coords : List Nat)
    (dim : Nat→Nat) (fixed : List (Nat×Nat)) (a : Class) (p y : Nat)
    (ha : a∈xs) (hc : fixedCompatible a fixed)
    (hp : actualSupport coords dim a=[p])
    (hy : y∈actualPureAtoms xs coords dim fixed p) :
    y%projectionDiv a (dim p)≠a.residue%projectionDiv a (dim p) := by
  intro he
  have hall : (xs.all (fun a=> !pureExcludes coords dim fixed a p y))=true :=
    (List.mem_filter.mp hy).2
  have hb := List.all_eq_true.mp hall a ha
  have htrue : pureExcludes coords dim fixed a p y=true := by
    simp [pureExcludes,(fixedOK_iff a fixed).mpr hc,hp,he]
  simp [htrue] at hb

/-- The event list consists exactly of compatible original indices whose
support contains at least two exterior coordinates. -/
def actualMixedEvents (xs : List Class) (coords : List Nat)
    (dim : Nat→Nat) (fixed : List (Nat×Nat)) : List Nat :=
  (List.range xs.length).filter (fun e=>
    fixedOK (classAtIndex xs e) fixed &&
      decide (2≤(actualSupport coords dim (classAtIndex xs e)).length))

theorem actualMixedEvents_nodup (xs : List Class) (coords : List Nat)
    (dim : Nat→Nat) (fixed : List (Nat×Nat)) :
    (actualMixedEvents xs coords dim fixed).Nodup :=
  List.nodup_range.filter _

theorem actualMixedEvents_present (xs : List Class) (coords : List Nat)
    (dim : Nat→Nat) (fixed : List (Nat×Nat)) (a : Class)
    (ha : a∈xs) (hc : fixedCompatible a fixed)
    (hl : 2≤(actualSupport coords dim a).length) :
    ∃ e∈actualMixedEvents xs coords dim fixed,classAtIndex xs e=a := by
  obtain ⟨e,he,hea⟩ := classAtIndex_of_mem xs a ha
  refine ⟨e,?_,hea⟩
  simp [actualMixedEvents,he,hea,(fixedOK_iff a fixed).mpr hc,hl]

/-- All real residues and the dummy are now determined by original
classes and the chosen CRT axes. Only the (nonnegative integer) weights
are supplied by the numerical certificate. -/
def actualProductSpace (xs : List Class) (coords : List Nat)
    (dim : Nat→Nat) (fixed : List (Nat×Nat)) (weight : Nat→Nat→Nat) : ProductSpace :=
  ⟨coords,fun p=>dim p :: actualPureAtoms xs coords dim fixed p,weight⟩

theorem actualProductAtoms_nodup (xs : List Class) (coords : List Nat)
    (dim : Nat→Nat) (fixed : List (Nat×Nat)) (weight : Nat→Nat→Nat) (p : Nat) :
    ((actualProductSpace xs coords dim fixed weight).atoms p).Nodup := by
  apply List.nodup_cons.mpr
  refine ⟨?_,List.nodup_range.filter _⟩
  intro h
  have hh:=actualPureAtoms_bound xs coords dim fixed p (dim p) h
  omega

def actualLiteralEvents (xs : List Class) (coords : List Nat)
    (dim : Nat→Nat) (fixed : List (Nat×Nat)) (weight : Nat→Nat→Nat)
    (coordsND : coords.Nodup)
    (massPos : 0<totalMass (actualProductSpace xs coords dim fixed weight) coords) : LiteralEvents :=
  { space := actualProductSpace xs coords dim fixed weight
    support := fun e=>actualSupport coords dim (classAtIndex xs e)
    realAtoms := actualPureAtoms xs coords dim fixed
    cyl := fun e p y=>decide
      (y%projectionDiv (classAtIndex xs e) (dim p) =
        (classAtIndex xs e).residue%projectionDiv (classAtIndex xs e) (dim p))
    coordsND := coordsND
    atomsND := fun p _=>actualProductAtoms_nodup xs coords dim fixed weight p
    supportCoords := fun _ p h=>(List.mem_filter.mp h).1
    realSubset := fun p y h=>List.mem_cons_of_mem _ h
    massPos := massPos }

/-- Apart from choosing an inner point avoiding all classes without
outer support, there is no remaining arbitrary localization, pure-event
or mixed-event inventory premise. -/
def actualCanonicalInventory (xs : List Class) (coords : List Nat)
    (dim : Nat→Nat) (fixed : List (Nat×Nat)) (weight : Nat→Nat→Nat)
    (coordsND : coords.Nodup)
    (massPos : 0<totalMass (actualProductSpace xs coords dim fixed weight) coords)
    (zeroAvoid : ∀ a∈xs,fixedCompatible a fixed→actualSupport coords dim a≠[]) :
    CanonicalProjectionInventory xs (actualLiteralEvents xs coords dim fixed weight coordsND massPos)
      (actualMixedEvents xs coords dim fixed) dim fixed :=
  { labelClass := classAtIndex xs
    zeroAvoid := zeroAvoid
    pureAvoid := fun a ha hc p hp y hy=>actualPureAtoms_avoid xs coords dim fixed a p y ha hc hp hy
    mixedPresent := fun a ha hc hl=>actualMixedEvents_present xs coords dim fixed a ha hc hl
    exactSupport := fun _=>rfl
    exactCylinder := fun _ _ _ _ _=>rfl }

#print axioms fixedOK_iff
#print axioms classAtIndex_of_mem
#print axioms actualPureAtoms_avoid
#print axioms actualMixedEvents_present
#print axioms actualCanonicalInventory
end EP273.CliqueLLL

namespace EP273.CliqueLLL
open EP273.Reduction
set_option autoImplicit false
set_option maxHeartbeats 0

/-- The remaining source-level input consists of an inner point and its
outer numerical pricing certificate. Canonical real atoms, event IDs,
supports and literal cylinders are constructed rather than assumed. -/
structure ActualConflictInput (xs : List Class) where
  coords : List Nat
  dim : Nat→Nat
  fixed : List (Nat×Nat)
  weight : Nat→Nat→Nat
  coordsND : coords.Nodup
  massPos : 0<totalMass (actualProductSpace xs coords dim fixed weight) coords
  zeroAvoid : ∀ a∈xs,fixedCompatible a fixed→actualSupport coords dim a≠[]
  primePowers : ∀ p∈coords,∃ q k,PrimeN q ∧ dim p=q^k
  coordinateOK : CoordinateOK (coords.map dim++fixed.map Prod.fst)
  fixedBound : ∀ t∈fixed,t.2<t.1
  P : ConflictPrices
  literalExact : P.L=actualLiteralEvents xs coords dim fixed weight coordsND massPos
  eventsExact : P.events=actualMixedEvents xs coords dim fixed
  eventBudget : ∀ e∈P.events,
    literalEventMass P.L e*P.den e*prod P.den (conflicts (literalConflict P.L) e P.events)≤
      totalMass P.L.space P.L.space.coords*P.num e*
        prod (fun f=>P.den f-P.num f) (conflicts (literalConflict P.L) e P.events)
  order : List Nat
  orderND : order.Nodup
  orderExact : ∀ p,p∈order↔p∈coords
  K : Nat
  loss : Nat→Nat
  charge : ∀ p∈order,
    K*min (P.L.space.weight p (dim p)*prod P.den (clique P.L.support p P.events))
      (coordMass P.L.space p*prod (fun e=>P.den e-P.num e) (clique P.L.support p P.events))*
      prod (realWeight P.L.space dim) (firstBefore p order)≤
    loss p*(coordMass P.L.space p*prod (fun e=>P.den e-P.num e) (clique P.L.support p P.events))*
      prod (coordMass P.L.space) (firstBefore p order)
  strict : nsum loss order<K

def ActualConflictInput.canonicalCertificate {xs : List Class}
    (A : ActualConflictInput xs) : CanonicalConflictCertificate xs := by
  have hc : A.P.L.space.coords=A.coords := by rw [A.literalExact]; rfl
  have hr : A.P.L.realAtoms=actualPureAtoms xs A.coords A.dim A.fixed := by
    rw [A.literalExact]; rfl
  have hatoms : ∀ p, A.P.L.space.atoms p=A.dim p::actualPureAtoms xs A.coords A.dim A.fixed p := by
    intro p
    rw [A.literalExact]; rfl
  exact
    { P := A.P, dim := A.dim, fixed := A.fixed
      inventory := by
        rw [A.literalExact,A.eventsExact]
        exact actualCanonicalInventory xs A.coords A.dim A.fixed A.weight
          A.coordsND A.massPos A.zeroAvoid
      primePowers := by intro p h; exact A.primePowers p (hc ▸ h)
      eventND := by rw [A.eventsExact]; exact actualMixedEvents_nodup xs A.coords A.dim A.fixed
      eventBudget := A.eventBudget
      coordinateOK := by rw [hc]; exact A.coordinateOK
      fixedBound := A.fixedBound
      realBound := by
        intro p _ y hy
        rw [hr] at hy
        exact actualPureAtoms_bound xs A.coords A.dim A.fixed p y hy
      dummy := A.dim
      dummyMem := by intro p _; rw [hatoms]; simp
      dummyNotReal := by
        intro p _ h
        rw [hr] at h
        have hh := actualPureAtoms_bound xs A.coords A.dim A.fixed p (A.dim p) h
        omega
      realOrDummy := by
        intro p _ y hy
        rw [hatoms] at hy
        rw [hr]
        rcases List.mem_cons.mp hy with h|h
        · exact Or.inr h
        · exact Or.inl h
      order := A.order
      orderND := A.orderND
      orderExact := by intro p; rw [hc]; exact A.orderExact p
      K := A.K
      loss := A.loss
      charge := A.charge
      strict := A.strict }

theorem actual_conflict_input_excludes (xs : List Class) (A : ActualConflictInput xs) :
    ¬ IntCover xs :=
  canonical_conflict_certificate_excludes xs A.canonicalCertificate

/-- Exact current end-to-end goal. Proving existence of the input for
every legal family, including the strict numerical deficit, is open. -/
theorem original_from_actual_conflict_inputs
    (h : ∀ xs : List Class,Legal xs→Nonempty (ActualConflictInput xs)) :
    ∀ xs : List Class,Legal xs→¬ IntCover xs := by
  intro xs hl
  obtain ⟨A⟩:=h xs hl
  exact actual_conflict_input_excludes xs A

#print axioms ActualConflictInput.canonicalCertificate
#print axioms actual_conflict_input_excludes
#print axioms original_from_actual_conflict_inputs
end EP273.CliqueLLL
