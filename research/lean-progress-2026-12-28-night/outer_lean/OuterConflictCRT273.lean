import OuterConflictSurvival273
import CRT273
namespace EP273.CliqueLLL
open EP273.Reduction
set_option autoImplicit false
set_option maxHeartbeats 0

/-- The original modulus need not be enumerated up to a cutoff. A class
hit implies each of its divisor congruences, exact for any Nat divisor. -/
theorem hits_divisor (a : Class) (n d : Nat) (hd : d∣a.modulus) (hh : Hits a n) :
    n%d=a.residue%d := by
  have h:=congrArg (fun z=>z%d) hh
  change (n%a.modulus)%d=(a.residue%a.modulus)%d at h
  rw [Nat.mod_mod_of_dvd n hd,Nat.mod_mod_of_dvd a.residue hd] at h
  exact h

theorem slots_residueVector (slots : List (Nat×Nat)) (h : ∀ t∈slots,t.2<t.1) :
    ResidueVector (slots.map Prod.fst) (slots.map Prod.snd) := by
  induction slots with
  | nil=>exact .nil
  | cons a as ih=>exact .cons (h a (by simp)) (ih (fun t ht=>h t (by simp [ht])))

theorem slots_decode_member (slots : List (Nat×Nat)) (n : Nat)
    (h : coordMap (slots.map Prod.fst) n=slots.map Prod.snd) :
    ∀ t∈slots,n%t.1=t.2 := by
  induction slots with
  | nil=>simp
  | cons a as ih=>
    intro t ht
    have h' : n%a.1 :: coordMap (as.map Prod.fst) n = a.2 :: as.map Prod.snd := h
    have hh:=List.cons.inj h'
    rcases List.mem_cons.mp ht with he|he
    · subst t; exact hh.1
    · exact ih hh.2 t he

/-- Exact localization for an original finite class inventory. Each
original class is either incompatible with a fixed inner coordinate,
removed by a pure-axis restriction, or projects onto a specified
literal mixed rectangle. Divisibility is enough for the one needed
implication (original hit -> projected rectangle hit), so enlargements
of mixed rectangles are allowed. Every original class must be accounted
for; the condition does not assume it is already uncovered. -/
def ConflictLocalized (xs : List Class) (D : ConflictRealData) (dim : Nat→Nat) (fixed : List (Nat×Nat)) : Prop :=
  ∀ a∈xs,
    (∃ t∈fixed,∃ d,d∣a.modulus ∧ d∣t.1 ∧ t.2%d≠a.residue%d) ∨
    (∃ p∈D.L.space.coords,∃ d,d∣a.modulus ∧ d∣dim p ∧ ∀ y∈D.L.realAtoms p,y%d≠a.residue%d) ∨
    (∃ e∈D.events,∀ p∈D.L.support e,∃ d,d∣a.modulus ∧ d∣dim p ∧
      ∀ y∈D.L.realAtoms p,y%d=a.residue%d→D.L.cyl e p y=true)

/-- Decode one actual real conflict survivor into a nonnegative integer
hitting none of the original classes. Fixed inner coordinates may be
included in the CRT without passing through the adaptive outer product. -/
theorem conflict_survivor_uncovered (xs : List Class) (D : ConflictRealData) (dim : Nat→Nat)
    (fixed : List (Nat×Nat))
    (hCRT : CoordinateOK (D.L.space.coords.map dim++fixed.map Prod.fst))
    (hfixed : ∀ t∈fixed,t.2<t.1)
    (hreal : ∀ p∈D.L.space.coords,∀ y∈D.L.realAtoms p,y<dim p)
    (hloc : ConflictLocalized xs D dim fixed)
    (x : Assignment) (hg : conflictGoodGate D x=true) :
    ∃ n : Nat,∀ a∈xs,¬ Hits a n := by
  have hg' : avoidGate D.L D.events x=true ∧ ∀ p∈D.L.space.coords,x p∈D.L.realAtoms p := by
    simpa [conflictGoodGate,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] using hg
  let slots:=(D.L.space.coords.map (fun p=>(dim p,x p)))++fixed
  have hslots : ∀ t∈slots,t.2<t.1 := by
    intro t ht
    rcases List.mem_append.mp ht with ht|ht
    · obtain ⟨p,hp,he⟩:=List.mem_map.mp ht
      rw [←he]
      exact hreal p hp (x p) (hg'.2 p hp)
    · exact hfixed t ht
  have hCRT' : CoordinateOK (slots.map Prod.fst) := by
    simpa [slots,List.map_map,Function.comp_def] using hCRT
  obtain ⟨n,_,hn⟩:=crt_list (slots.map Prod.fst) (slots.map Prod.snd) hCRT' (slots_residueVector slots hslots)
  have hdecode:=slots_decode_member slots n hn
  have houter : ∀ p∈D.L.space.coords,n%dim p=x p := by
    intro p hp
    exact hdecode (dim p,x p) (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨p,hp,rfl⟩)))
  have hinner : ∀ t∈fixed,n%t.1=t.2 := fun t ht=>hdecode t (List.mem_append.mpr (Or.inr ht))
  refine ⟨n,?_⟩
  intro a ha hh
  rcases hloc a ha with h|h|h
  · obtain ⟨t,ht,d,hd,htd,hbad⟩:=h
    apply hbad
    rw [←hinner t ht,Nat.mod_mod_of_dvd n htd]
    exact hits_divisor a n d hd hh
  · obtain ⟨p,hp,d,hd,hpd,hbad⟩:=h
    apply hbad (x p) (hg'.2 p hp)
    rw [←houter p hp,Nat.mod_mod_of_dvd n hpd]
    exact hits_divisor a n d hd hh
  · obtain ⟨e,he,hproj⟩:=h
    have hHit : eventGate D.L e x=true := by
      apply List.all_eq_true.mpr
      intro p hp
      have hp':=D.L.supportCoords e p hp
      obtain ⟨d,hd,hpd,hc⟩:=hproj p hp
      have hr : x p%d=a.residue%d := by
        rw [←houter p hp',Nat.mod_mod_of_dvd n hpd]
        exact hits_divisor a n d hd hh
      simp [localGate,List.contains_iff_mem,hg'.2 p hp',hc (x p) (hg'.2 p hp') hr]
    have hav : (!eventGate D.L e x)=true := (List.all_eq_true.mp hg'.1) e he
    simp [hHit] at hav

/-- Source-level bridge with one explicit finite localization and one
strict exact first-dummy certificate. This is not the unresolved global
claim: obtaining these certificates for every hypothetical covering
family remains a numerical/structural task. -/
structure ConflictOriginalCertificate (xs : List Class) where
  D : ConflictRealData
  dim : Nat→Nat
  fixed : List (Nat×Nat)
  coordinateOK : CoordinateOK (D.L.space.coords.map dim++fixed.map Prod.fst)
  fixedBound : ∀ t∈fixed,t.2<t.1
  realBound : ∀ p∈D.L.space.coords,∀ y∈D.L.realAtoms p,y<dim p
  localized : ConflictLocalized xs D dim fixed
  order : List Nat
  orderND : order.Nodup
  orderExact : ∀ p,p∈order↔p∈D.L.space.coords
  K : Nat
  loss : Nat→Nat
  charge : ∀ p∈order,K*conflictDummyCap D p*prod (realWeight D.L.space D.dummy) (firstBefore p order)≤
      loss p*conflictDummyDen D p*prod (coordMass D.L.space) (firstBefore p order)
  strict : nsum loss order<K

theorem conflict_original_excludes (xs : List Class) (C : ConflictOriginalCertificate xs) : ¬ IntCover xs := by
  obtain ⟨_,x,hx⟩:=conflict_firstDummy_survival C.D C.order C.orderND C.orderExact C.K C.loss C.charge C.strict
  obtain ⟨n,hn⟩:=conflict_survivor_uncovered xs C.D C.dim C.fixed C.coordinateOK C.fixedBound C.realBound C.localized x hx
  intro hc
  obtain ⟨a,ha,hh⟩:=int_to_nat_cover xs hc n
  exact hn a ha hh

/-- Exact quantified entry point. No bound on period, prime values,
moduli, multiplicity, or number of axes is asserted by this bridge. -/
theorem original_from_conflict_certificates
    (h : ∀ xs : List Class,Legal xs→Nonempty (ConflictOriginalCertificate xs)) :
    ∀ xs : List Class,Legal xs→¬ IntCover xs := by
  intro xs hl
  obtain ⟨C⟩:=h xs hl
  exact conflict_original_excludes xs C

#print axioms conflict_survivor_uncovered
#print axioms conflict_original_excludes
#print axioms original_from_conflict_certificates
end EP273.CliqueLLL
