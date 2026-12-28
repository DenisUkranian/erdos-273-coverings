import OuterConflictDummy273
namespace EP273.CliqueLLL
set_option autoImplicit false
set_option maxHeartbeats 0

structure ConflictRealData extends SelfConflictPrices where
  dummy : Nat→Nat
  dummyMem : ∀ p∈L.space.coords,dummy p∈L.space.atoms p
  dummyNotReal : ∀ p∈L.space.coords,dummy p∉L.realAtoms p
  realOrDummy : ∀ p∈L.space.coords,∀ y∈L.space.atoms p,y∈L.realAtoms p ∨ y=dummy p

def conflictGoodGate (D : ConflictRealData) (x : Assignment) : Bool :=
  avoidGate D.L D.events x && (D.L.space.coords.all (fun p=>(D.L.realAtoms p).contains (x p)))
def conflictGoodMass (D : ConflictRealData) : Nat := mass D.L.space (fun x=>bInd (conflictGoodGate D x))

def conflictDummyNum (D : ConflictRealData) (p : Nat) : Nat :=
  D.L.space.weight p (D.dummy p)*prod D.den (clique D.L.support p D.events)
def conflictDummyDen (D : ConflictRealData) (p : Nat) : Nat :=
  coordMass D.L.space p*prod (fun e=>D.den e-D.num e) (clique D.L.support p D.events)
def conflictDummyCap (D : ConflictRealData) (p : Nat) : Nat :=
  min (conflictDummyNum D p) (conflictDummyDen D p)

theorem conflict_avoid_depends_full (L : LiteralEvents) (F : List Nat) :
    Depends (fun x=>bInd (avoidGate L F x)) L.space.coords := by
  intro x y h
  apply avoid_depends L F x y
  intro p hp
  obtain ⟨e,he,hpe⟩:=List.mem_flatMap.mp hp
  exact h p (L.supportCoords e p hpe)

theorem conflict_event_dummy_false (L : LiteralEvents) (e p d : Nat) (x : Assignment)
    (hp : p∈L.support e) (hd : d∉L.realAtoms p) : eventGate L e (update x p d)=false := by
  have hc : (L.realAtoms p).contains d=false := by
    cases h:(L.realAtoms p).contains d
    · rfl
    · exact False.elim (hd (List.contains_iff_mem.mp h))
  cases he:eventGate L e (update x p d)
  · rfl
  · have hh := (List.all_eq_true.mp he) p hp
    simp [localGate,update,hc] at hh
    exact False.elim (hd hh.1)

/-- Literal real-only forbidden rectangles are monotone under replacing
any coordinate by a dummy. No extra event structure premise. -/
theorem conflict_avoid_dummy_mono (L : LiteralEvents) (F : List Nat) (p d : Nat)
    (hd : d∉L.realAtoms p) (x : Assignment) :
    bInd (avoidGate L F x)≤bInd (avoidGate L F (update x p d)) := by
  cases hx:avoidGate L F x
  · simp [bInd]
  · have hh : avoidGate L F (update x p d)=true := by
      apply List.all_eq_true.mpr
      intro e he
      by_cases hp:p∈L.support e
      · rw [conflict_event_dummy_false L e p d x hp hd]
        rfl
      · have hEq : eventGate L e (update x p d)=eventGate L e x := by
          apply gateOver_congr
          intro q hq
          have hne:q≠p:=fun h=>hp (h ▸ hq)
          simp [update,hne]
        rw [hEq]
        exact (List.all_eq_true.mp hx) e he
    simp [hh]

theorem conflict_realMask_bool (d : Nat→Nat) (ps : List Nat) (x : Assignment) :
    realMask d ps x=bInd (ps.all (fun p=>decide (x p≠d p))) := by
  induction ps with
  | nil=>rfl
  | cons p ps ih=>
    change realIndicator p (d p) x*realMask d ps x=bInd (decide (x p≠d p) && ps.all (fun q=>decide (x q≠d q)))
    rw [ih]
    by_cases h:x p=d p <;> cases ps.all (fun q=>decide (x q≠d q)) <;> simp [realIndicator,bInd,h]

theorem conflict_realMask_good (D : ConflictRealData) (ps : List Nat)
    (hps : ∀ p,p∈ps↔p∈D.L.space.coords)
    (hdreal : ∀ p∈D.L.space.coords,D.dummy p∉D.L.realAtoms p) :
    mass D.L.space (fun x=>bInd (avoidGate D.L D.events x)*realMask D.dummy ps x)=conflictGoodMass D := by
  have hpoint : ∀ x,(∀ p∈D.L.space.coords,x p∈D.L.space.atoms p)→
      bInd (avoidGate D.L D.events x)*realMask D.dummy ps x=bInd (conflictGoodGate D x) := by
    intro x hx
    rw [conflict_realMask_bool]
    have he : ps.all (fun p=>decide (x p≠D.dummy p))=D.L.space.coords.all (fun p=>(D.L.realAtoms p).contains (x p)) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true,decide_eq_true_eq,List.contains_iff_mem]
      constructor
      · intro h p hp
        exact (D.realOrDummy p hp (x p) (hx p hp)).resolve_right (h p ((hps p).mpr hp))
      · intro h p hp he
        have hp':= (hps p).mp hp
        exact hdreal p hp' (he ▸ h p hp')
    rw [he]
    unfold conflictGoodGate
    cases avoidGate D.L D.events x <;> cases D.L.space.coords.all (fun p=>(D.L.realAtoms p).contains (x p)) <;> rfl
  unfold conflictGoodMass
  exact Nat.le_antisymm
    (mass_mono_valid _ _ _ D.L.coordsND (fun x hx=>Nat.le_of_eq (hpoint x hx)))
    (mass_mono_valid _ _ _ D.L.coordsND (fun x hx=>Nat.le_of_eq (hpoint x hx).symm))

theorem conflict_dummy_cap_bound (D : ConflictRealData) (p : Nat) (hp : p∈D.L.space.coords) :
    mass D.L.space (fun x=>bInd (avoidGate D.L D.events x)*atomIndicator p (D.dummy p) x)*conflictDummyDen D p≤
      Zmass D.L D.events*conflictDummyCap D p := by
  have h:=self_conflict_dummy_bound D.toSelfConflictPrices p (D.dummy p) hp (D.dummyMem p hp) (D.dummyNotReal p hp)
  have hmono : mass D.L.space (fun x=>bInd (avoidGate D.L D.events x)*atomIndicator p (D.dummy p) x)≤Zmass D.L D.events := by
    apply mass_mono
    intro x
    cases hx:avoidGate D.L D.events x <;> by_cases hd:x p=D.dummy p <;> simp [bInd,atomIndicator,hx,hd]
  unfold conflictDummyCap
  by_cases he:conflictDummyNum D p≤conflictDummyDen D p
  · rw [Nat.min_eq_left he]
    simpa [conflictDummyDen,conflictDummyNum,Nat.mul_assoc] using h
  · rw [Nat.min_eq_right (by omega)]
    exact Nat.mul_le_mul_right _ hmono

theorem conflict_dummy_den_pos (D : ConflictRealData) (p : Nat) (hp : p∈D.L.space.coords) : 0<conflictDummyDen D p :=
  Nat.mul_pos (D.coordMassPos p hp) (prod_pos _ _ (fun e _=>by have:=D.numLT e; omega))

/-- Conflict-sensitive survivor mass with exact first-dummy improvement,
under the self-consistent literal event price certificate. -/
theorem conflict_firstDummy_mass (D : ConflictRealData) (ps : List Nat)
    (hpsnd : ps.Nodup) (hps : ∀ p,p∈ps↔p∈D.L.space.coords)
    (K : Nat) (loss : Nat→Nat)
    (hcharge : ∀ p∈ps,K*conflictDummyCap D p*prod (realWeight D.L.space D.dummy) (firstBefore p ps)≤
      loss p*conflictDummyDen D p*prod (coordMass D.L.space) (firstBefore p ps)) :
    Zmass D.L D.events*(K-nsum loss ps)≤conflictGoodMass D*K := by
  have h:=firstDummy_budget D.L.space (fun x=>bInd (avoidGate D.L D.events x)) D.dummy ps
    D.L.coordsND hpsnd (fun p hp=>(hps p).mp hp) (fun p hp=>D.L.atomsND p ((hps p).mp hp))
    (fun p hp=>D.dummyMem p ((hps p).mp hp)) (fun p hp=>D.coordMassPos p ((hps p).mp hp))
    D.L.massPos (conflict_avoid_depends_full D.L D.events)
    (fun p hp=>conflict_avoid_dummy_mono D.L D.events p (D.dummy p) (D.dummyNotReal p ((hps p).mp hp)))
    (conflictDummyCap D) (conflictDummyDen D) loss K
    (fun p hp=>conflict_dummy_den_pos D p ((hps p).mp hp))
    (fun p hp=>conflict_dummy_cap_bound D p ((hps p).mp hp)) hcharge
  rw [conflict_realMask_good D ps hps D.dummyNotReal] at h
  exact h

theorem conflict_firstDummy_survival (D : ConflictRealData) (ps : List Nat)
    (hpsnd : ps.Nodup) (hps : ∀ p,p∈ps↔p∈D.L.space.coords)
    (K : Nat) (loss : Nat→Nat)
    (hcharge : ∀ p∈ps,K*conflictDummyCap D p*prod (realWeight D.L.space D.dummy) (firstBefore p ps)≤
      loss p*conflictDummyDen D p*prod (coordMass D.L.space) (firstBefore p ps))
    (hbudget : nsum loss ps<K) : 0<conflictGoodMass D ∧ ∃ x,conflictGoodGate D x=true := by
  have h:=conflict_firstDummy_mass D ps hpsnd hps K loss hcharge
  have hp:=Nat.mul_pos (self_lopsided_avoid_positive D.toSelfConflictPrices) (show 0<K-nsum loss ps by omega)
  have hg:0<conflictGoodMass D := by
    by_cases he:conflictGoodMass D=0
    · rw [he,Nat.zero_mul] at h; omega
    · omega
  refine ⟨hg,?_⟩
  by_cases hex:∃ x,conflictGoodGate D x=true
  · exact hex
  · exfalso
    have he : conflictGoodMass D=0 := by
      unfold conflictGoodMass mass
      have hf : (fun x=>bInd (conflictGoodGate D x))=(fun _=>0) := by
        funext x
        cases hx:conflictGoodGate D x
        · rfl
        · exact False.elim (hex ⟨x,hx⟩)
      rw [hf,expect_const,Nat.mul_zero]
    omega

/-- Discarding dummy assignments preserves the same arbitrary-rectangle
cap, now stated for the exact good submeasure used in the survival proof. -/
theorem conflict_good_arbitrary_cap (D : ConflictRealData) (S : List Nat) (g : Nat→Nat→Bool)
    (hS : S.Nodup) (hSsub : ∀ p∈S,p∈D.L.space.coords)
    (hreal : ∀ p∈S,∀ y,g p y=true→y∈D.L.realAtoms p) :
    mass D.L.space (fun x=>lopRectInd (lopQueryGate S g) D.L.space.coords x*bInd (conflictGoodGate D x))*prod D.fDen S≤
      Zmass D.L D.events*prod (conflictAxisNum D.L D.fNum g) S := by
  apply Nat.le_trans _ (self_conflict_arbitrary_cap D.toSelfConflictPrices S g hS hSsub hreal)
  apply Nat.mul_le_mul_right
  apply mass_mono
  intro x
  apply Nat.mul_le_mul_left
  unfold conflictGoodGate
  cases avoidGate D.L D.events x <;> cases D.L.space.coords.all (fun p=>(D.L.realAtoms p).contains (x p)) <;> decide

#print axioms conflict_good_arbitrary_cap
#print axioms conflict_firstDummy_mass
#print axioms conflict_firstDummy_survival
end EP273.CliqueLLL
