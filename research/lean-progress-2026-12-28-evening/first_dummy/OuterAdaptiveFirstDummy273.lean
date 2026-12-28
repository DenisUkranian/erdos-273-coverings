import OuterFirstDummyPartition273
import OuterWeightedAdaptive273
namespace EP273.CliqueLLL
set_option autoImplicit false
set_option maxHeartbeats 0

theorem avoid_depends_full (L : LiteralEvents) (F : List Nat) :
    Depends (fun x=>bInd (avoidGate L F x)) L.space.coords := by
  intro x y h
  apply avoid_depends L F x y
  intro p hp
  obtain ⟨e,he,hpe⟩:=List.mem_flatMap.mp hp
  exact h p (L.supportCoords e p hpe)

theorem event_dummy_false (L : LiteralEvents) (e p d : Nat) (x : Assignment)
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
theorem avoid_dummy_mono (L : LiteralEvents) (F : List Nat) (p d : Nat)
    (hd : d∉L.realAtoms p) (x : Assignment) :
    bInd (avoidGate L F x)≤bInd (avoidGate L F (update x p d)) := by
  cases hx:avoidGate L F x
  · simp [bInd]
  · have hh : avoidGate L F (update x p d)=true := by
      apply List.all_eq_true.mpr
      intro e he
      by_cases hp:p∈L.support e
      · rw [event_dummy_false L e p d x hp hd]
        rfl
      · have hEq : eventGate L e (update x p d)=eventGate L e x := by
          apply gateOver_congr
          intro q hq
          have hne:q≠p:=fun h=>hp (h ▸ hq)
          simp [update,hne]
        rw [hEq]
        exact (List.all_eq_true.mp hx) e he
    simp [hh]

theorem realMask_bool (d : Nat→Nat) (ps : List Nat) (x : Assignment) :
    realMask d ps x=bInd (ps.all (fun p=>decide (x p≠d p))) := by
  induction ps with
  | nil=>rfl
  | cons p ps ih=>
    change realIndicator p (d p) x*realMask d ps x=bInd (decide (x p≠d p) && ps.all (fun q=>decide (x q≠d q)))
    rw [ih]
    by_cases h:x p=d p <;> cases ps.all (fun q=>decide (x q≠d q)) <;> simp [realIndicator,bInd,h]

theorem weighted_realMask_good (D : weighted_AdaptiveLiteral) (ps : List Nat)
    (hps : ∀ p,p∈ps↔p∈D.L.space.coords)
    (hdreal : ∀ p∈D.L.space.coords,D.dummy p∉D.L.realAtoms p) :
    mass D.L.space (fun x=>bInd (avoidGate D.L D.events x)*realMask D.dummy ps x)=weighted_adaptiveGoodMass D := by
  have hpoint : ∀ x,(∀ p∈D.L.space.coords,x p∈D.L.space.atoms p)→
      bInd (avoidGate D.L D.events x)*realMask D.dummy ps x=bInd (weighted_adaptiveGoodGate D x) := by
    intro x hx
    rw [realMask_bool]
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
    unfold weighted_adaptiveGoodGate
    cases avoidGate D.L D.events x <;> cases D.L.space.coords.all (fun p=>(D.L.realAtoms p).contains (x p)) <;> rfl
  unfold weighted_adaptiveGoodMass
  exact Nat.le_antisymm
    (mass_mono_valid _ _ _ D.L.coordsND (fun x hx=>Nat.le_of_eq (hpoint x hx)))
    (mass_mono_valid _ _ _ D.L.coordsND (fun x hx=>Nat.le_of_eq (hpoint x hx).symm))

/-- The same adaptive submeasure as before, with improved first-dummy
mass and hence unchanged arbitrary rectangle upper caps. Order is free.
Only the scalar first-dummy charge certificate remains an input. -/
theorem weighted_adaptive_firstDummy_mass (D : weighted_AdaptiveLiteral) (ps : List Nat)
    (hpsnd : ps.Nodup) (hps : ∀ p,p∈ps↔p∈D.L.space.coords)
    (hdreal : ∀ p∈D.L.space.coords,D.dummy p∉D.L.realAtoms p)
    (K : Nat) (loss : Nat→Nat)
    (hcharge : ∀ p∈ps,K*((D.A p).base-(D.A p).good)*
      prod (realWeight D.L.space D.dummy) (firstBefore p ps)≤
      loss p*(D.A p).base*prod (coordMass D.L.space) (firstBefore p ps)) :
    Zmass D.L D.events*(K-nsum loss ps)≤weighted_adaptiveGoodMass D*K := by
  have h:=firstDummy_budget D.L.space (fun x=>bInd (avoidGate D.L D.events x)) D.dummy ps
    D.L.coordsND hpsnd (fun p hp=>(hps p).mp hp) (fun p hp=>D.L.atomsND p ((hps p).mp hp))
    (fun p _=>D.dummyMem p) (fun p _=>by rw [D.coordMass_eq p]; exact adaptive_muDen_pos (D.A p))
    D.L.massPos (avoid_depends_full D.L D.events) (fun p hp=>avoid_dummy_mono D.L D.events p (D.dummy p) (hdreal p ((hps p).mp hp)))
    (fun p=>(D.A p).base-(D.A p).good) (fun p=>(D.A p).base) loss K
    (fun p _=>adaptive_base_pos (D.A p))
    (fun p hp=>by simpa [weighted_adaptiveDummyJoint,Zmass,Nat.mul_comm] using weighted_adaptive_dummy_joint_bound D p ((hps p).mp hp)) hcharge
  rw [weighted_realMask_good D ps hps hdreal] at h
  exact h

theorem weighted_adaptive_firstDummy_survival (D : weighted_AdaptiveLiteral) (ps : List Nat)
    (hpsnd : ps.Nodup) (hps : ∀ p,p∈ps↔p∈D.L.space.coords)
    (hdreal : ∀ p∈D.L.space.coords,D.dummy p∉D.L.realAtoms p)
    (K : Nat) (loss : Nat→Nat)
    (hcharge : ∀ p∈ps,K*((D.A p).base-(D.A p).good)*
      prod (realWeight D.L.space D.dummy) (firstBefore p ps)≤
      loss p*(D.A p).base*prod (coordMass D.L.space) (firstBefore p ps))
    (hbudget : nsum loss ps<K) : 0<weighted_adaptiveGoodMass D := by
  have h:=weighted_adaptive_firstDummy_mass D ps hpsnd hps hdreal K loss hcharge
  have hp:=Nat.mul_pos (weighted_adaptive_literal_ratio D).1 (show 0<K-nsum loss ps by omega)
  by_cases he:weighted_adaptiveGoodMass D=0
  · rw [he,Nat.zero_mul] at h
    omega
  · omega

#print axioms avoid_dummy_mono
#print axioms weighted_adaptive_firstDummy_mass
#print axioms weighted_adaptive_firstDummy_survival
end EP273.CliqueLLL
