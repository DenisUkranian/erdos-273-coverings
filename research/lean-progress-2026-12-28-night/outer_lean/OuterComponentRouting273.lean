import OuterInternalPivotDebit273

namespace EP273.CliqueLLL
open EP273.Reduction
set_option autoImplicit false
set_option maxHeartbeats 400000

/-- A support partition can be chosen separately on each inner fiber.
If each block has a genuine surviving assignment, their independent
CRT coordinates can be assembled, regardless of multiplicity or rank. -/
theorem component_survivors_assemble (L : LiteralEvents) (E : List Nat)
    (comp : Nat → Nat) (owner : Nat → Nat)
    (hsupport : ∀ e∈E, ∀ p∈L.support e,comp p=owner e)
    (hlocal : ∀ b : Nat, ∃ x : Assignment,
      (∀ p∈L.space.coords,comp p=b → x p∈L.realAtoms p) ∧
      (∀ e∈E,owner e=b → eventGate L e x=false)) :
    ∃ z : Assignment,(∀ p∈L.space.coords,z p∈L.realAtoms p) ∧
      avoidGate L E z=true := by
  classical
  let sol : Nat→Assignment := fun b=>Classical.choose (hlocal b)
  let z : Assignment := fun p=>sol (comp p) p
  have hz : ∀ p∈L.space.coords,z p∈L.realAtoms p := by
    intro p hp
    exact (Classical.choose_spec (hlocal (comp p))).1 p hp rfl
  refine ⟨z,hz,?_⟩
  apply List.all_eq_true.mpr
  intro e he
  have hc : eventGate L e z=eventGate L e (Classical.choose (hlocal (owner e))) := by
    apply gateOver_congr
    intro p hp
    change sol (comp p) p=sol (owner e) p
    rw [hsupport e he p hp]
  rw [hc,(Classical.choose_spec (hlocal (owner e))).2 e he rfl]
  rfl

/-- If a cover survives a uniform four-coordinate exclusion theorem,
some component has more than four axes. The hypothesis is simultaneous,
on the SAME actual inner fiber; it cannot be combined across unrelated
positive-density witness sets. -/
theorem component_size_obstruction (L : LiteralEvents) (E : List Nat)
    (comp owner : Nat→Nat) (K : Nat)
    (hsupport : ∀ e∈E,∀ p∈L.support e,comp p=owner e)
    (Hcover : ¬ ∃ z : Assignment,(∀ p∈L.space.coords,z p∈L.realAtoms p) ∧
       avoidGate L E z=true)
    (hsmall : ∀ b : Nat, (L.space.coords.filter (fun p=>decide (comp p=b))).length≤K →
       ∃ x : Assignment,(∀ p∈L.space.coords,comp p=b → x p∈L.realAtoms p) ∧
        (∀ e∈E,owner e=b → eventGate L e x=false)) :
    ∃ b : Nat,K<(L.space.coords.filter (fun p=>decide (comp p=b))).length := by
  classical
  apply Classical.byContradiction
  intro H
  have hb : ∀ b, (L.space.coords.filter (fun p=>decide (comp p=b))).length≤K := by
    intro b
    apply Nat.le_of_not_gt
    intro h
    exact H ⟨b,h⟩
  exact Hcover (component_survivors_assemble L E comp owner hsupport (fun b=>hsmall b (hb b)))

/-- Route each mixed cylinder to just one of its actual coordinates.
A strict weighted deficit on every routed coordinate is sufficient.
The per-coordinate cylinder masses may overlap; if exact union masses
are available, they give the stronger version below. -/
def routeEvents (E : List Nat) (route : Nat→Nat) (p : Nat) :=
  E.filter (fun e=>decide (route e=p))
def routeBadMass (L : LiteralEvents) (E : List Nat) (route : Nat→Nat) (p : Nat) :=
  nsum (fun y=>L.space.weight p y *
    bInd ((routeEvents E route p).any (fun e=>localGate L e p y))) (L.realAtoms p)
def realAxisMass (L : LiteralEvents) (p : Nat) :=
  nsum (L.space.weight p) (L.realAtoms p)

theorem route_union_survives (L : LiteralEvents) (E : List Nat)
    (route : Nat→Nat)
    (hroute : ∀ e∈E,route e∈L.support e)
    (hstrict : ∀ p∈L.space.coords,routeBadMass L E route p<realAxisMass L p) :
    ∃ z : Assignment,(∀ p∈L.space.coords,z p∈L.realAtoms p) ∧
      avoidGate L E z=true := by
  classical
  have axis : ∀ p∈L.space.coords, ∃ y∈L.realAtoms p,
      (routeEvents E route p).any (fun e=>localGate L e p y)=false := by
    intro p hp
    apply Classical.byContradiction
    intro H
    have hall : ∀ y∈L.realAtoms p,
      (routeEvents E route p).any (fun e=>localGate L e p y)=true := by
      intro y hy
      cases h:(routeEvents E route p).any (fun e=>localGate L e p y)
      · exact False.elim (H ⟨y,hy,h⟩)
      · rfl
    have heq : routeBadMass L E route p=realAxisMass L p := by
      unfold routeBadMass realAxisMass nsum
      apply congrArg List.sum
      apply List.map_congr_left
      intro y hy
      simp [hall y hy,bInd]
    exact (Nat.ne_of_lt (hstrict p hp)) heq
  let z : Assignment := fun p=>if hp:p∈L.space.coords then Classical.choose (axis p hp) else 0
  have hz : ∀ p∈L.space.coords,z p∈L.realAtoms p := by
    intro p hp
    simp only [z,dif_pos hp]
    exact (Classical.choose_spec (axis p hp)).1
  refine ⟨z,hz,?_⟩
  apply List.all_eq_true.mpr
  intro e he
  have hr:=hroute e he
  have hp:=L.supportCoords e (route e) hr
  have hn : (routeEvents E route (route e)).any (fun j=>localGate L j (route e) (z (route e)))=false := by
    simp only [z,dif_pos hp]
    exact (Classical.choose_spec (axis (route e) hp)).2
  have hm : e∈routeEvents E route (route e) := by simp [routeEvents,he]
  cases h:eventGate L e z with
  | false => rfl
  | true =>
    have hloc:=List.all_eq_true.mp h (route e) hr
    have hhit : (routeEvents E route (route e)).any (fun j=>localGate L j (route e) (z (route e)))=true := List.any_eq_true.mpr ⟨e,hm,hloc⟩
    rw [hn] at hhit
    contradiction

theorem route_union_necessary (L : LiteralEvents) (E : List Nat)
    (route : Nat→Nat)
    (hroute : ∀ e∈E,route e∈L.support e)
    (Hcover : ¬ ∃ z : Assignment,(∀ p∈L.space.coords,z p∈L.realAtoms p) ∧
        avoidGate L E z=true) :
    ∃ p∈L.space.coords,realAxisMass L p≤routeBadMass L E route p := by
  classical
  apply Classical.byContradiction
  intro H
  have hs : ∀ p∈L.space.coords,routeBadMass L E route p<realAxisMass L p := by
    intro p hp
    apply Classical.byContradiction
    intro H'
    exact H ⟨p,hp,Nat.le_of_not_gt H'⟩
  exact Hcover (route_union_survives L E route hroute hs)

/-- GENERALIZED BLOCK ROUTING: one may enlarge each forbidden
rectangle by projecting onto a chosen nonempty fragment of its support.
The fragment lies in one chosen block, but the ORIGINAL event may span
arbitrarily many blocks. Thus a four-axis theorem CAN be used with
higher-rank mixed events when a certified routing assigns every event
to some safe block. This is stronger than connected-component stitching. -/
theorem projected_block_routing_survives (L : LiteralEvents) (E : List Nat)
    (comp owner : Nat→Nat) (fragment : Nat→List Nat)
    (hsub : ∀ e∈E,∀ p∈fragment e,p∈L.support e)
    (hblock : ∀ e∈E,∀ p∈fragment e,comp p=owner e)
    (hlocal : ∀ b : Nat,∃ x : Assignment,
       (∀ p∈L.space.coords,comp p=b → x p∈L.realAtoms p) ∧
       (∀ e∈E,owner e=b → gateOver L e (fragment e) x=false)) :
    ∃ z : Assignment,(∀ p∈L.space.coords,z p∈L.realAtoms p) ∧
        avoidGate L E z=true := by
  classical
  let sol : Nat→Assignment := fun b=>Classical.choose (hlocal b)
  let z : Assignment := fun p=>sol (comp p) p
  have hz : ∀ p∈L.space.coords,z p∈L.realAtoms p := by
    intro p hp
    exact (Classical.choose_spec (hlocal (comp p))).1 p hp rfl
  refine ⟨z,hz,?_⟩
  apply List.all_eq_true.mpr
  intro e he
  have hh : gateOver L e (fragment e) z=gateOver L e (fragment e) (sol (owner e)) := by
    apply gateOver_congr
    intro p hp
    change sol (comp p) p=sol (owner e) p
    rw [hblock e he p hp]
  rw [(Classical.choose_spec (hlocal (owner e))).2 e he rfl] at hh
  cases h:eventGate L e z with
  | false => rfl
  | true =>
    have ht : gateOver L e (fragment e) z=true := by
      apply List.all_eq_true.mpr
      intro p hp
      exact List.all_eq_true.mp h p (hsub e he p hp)
    rw [ht] at hh
    contradiction

theorem canonical_projected_block_excludes (xs : List Class) (L : LiteralEvents)
    (E : List Nat) (dim : Nat→Nat) (fixed : List (Nat×Nat))
    (C : CanonicalProjectionInventory xs L E dim fixed)
    (hCRT : CoordinateOK (L.space.coords.map dim++fixed.map Prod.fst))
    (hfixed : ∀ t∈fixed,t.2<t.1)
    (hreal : ∀ p∈L.space.coords,∀ y∈L.realAtoms p,y<dim p)
    (comp owner : Nat→Nat) (fragment : Nat→List Nat)
    (hsub : ∀ e∈E,∀ p∈fragment e,p∈L.support e)
    (hblock : ∀ e∈E,∀ p∈fragment e,comp p=owner e)
    (hlocal : ∀ b : Nat,∃ x : Assignment,
       (∀ p∈L.space.coords,comp p=b → x p∈L.realAtoms p) ∧
       (∀ e∈E,owner e=b → gateOver L e (fragment e) x=false)) :
    ¬IntCover xs := by
  obtain ⟨x,hx,hav⟩:=projected_block_routing_survives L E comp owner fragment hsub hblock hlocal
  obtain ⟨n,hn⟩:=critical_literal_decode xs L E dim fixed C hCRT hfixed hreal x hav hx
  intro hc
  obtain ⟨a,ha,hh⟩:=int_to_nat_cover xs hc n
  exact hn a ha hh

#print axioms canonical_projected_block_excludes
#print axioms projected_block_routing_survives
#print axioms component_survivors_assemble
#print axioms component_size_obstruction
#print axioms route_union_survives
#print axioms route_union_necessary
end EP273.CliqueLLL
