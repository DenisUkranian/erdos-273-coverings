import OuterSelfConflictArbitrary273
import OuterFirstDummyPartition273
namespace EP273.CliqueLLL
set_option autoImplicit false
set_option maxHeartbeats 0

def dummyQuery (d : Nat) (_ : Nat) (y : Nat) : Bool := decide (y=d)

theorem conflict_dummy_query_eq (L : LiteralEvents) (p d : Nat) (hp : p∈L.space.coords) (x : Assignment) :
    lopRectInd (lopQueryGate [p] (dummyQuery d)) L.space.coords x=atomIndicator p d x := by
  rw [lop_query_support_eq L [p] (dummyQuery d) x (fun q hq=>by
    have he:q=p:=by simpa using hq
    simpa [he] using hp)]
  simp [dummyQuery,atomIndicator,bInd]

theorem conflict_dummy_incident (L : LiteralEvents) (p d e : Nat) (hd : d∉L.realAtoms p) :
    lopConflict L [p] (dummyQuery d) e=incident L.support p e := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    obtain ⟨q,hq,hg⟩:=List.any_eq_true.mp h
    have hh:([p]:List Nat).contains q=true := by
      simp only [Bool.and_eq_true] at hg
      exact hg.1
    have he:q=p := by simpa using (List.contains_iff_mem.mp hh)
    simp [incident,List.contains_iff_mem,←he,hq]
  · intro h
    have he:p∈L.support e := by simpa [incident,List.contains_iff_mem] using h
    have hnone : (L.space.atoms p).any (fun y=>dummyQuery d p y && localGate L e p y)=false := by
      cases ha:(L.space.atoms p).any (fun y=>dummyQuery d p y && localGate L e p y)
      · rfl
      · obtain ⟨y,hy,hg⟩:=List.any_eq_true.mp ha
        have hh: y=d ∧ y∈L.realAtoms p ∧ L.cyl e p y=true := by simpa [dummyQuery,localGate,Bool.and_eq_true,List.contains_iff_mem] using hg
        exact False.elim (hd (hh.1 ▸ hh.2.1))
    apply List.any_eq_true.mpr
    exact ⟨p,he,by simp [hnone]⟩

/-- Exact conflict-conditioned dummy charge. No mixed event contains a
dummy, so all and only incident events conflict with this singleton query. -/
theorem self_conflict_dummy_bound (D : SelfConflictPrices) (p d : Nat)
    (hp : p∈D.L.space.coords) (hd : d∈D.L.space.atoms p) (hdreal : d∉D.L.realAtoms p) :
    mass D.L.space (fun x=>bInd (avoidGate D.L D.events x)*atomIndicator p d x)*coordMass D.L.space p*
      prod (fun e=>D.den e-D.num e) (clique D.L.support p D.events)≤
    Zmass D.L D.events*D.L.space.weight p d*prod D.den (clique D.L.support p D.events) := by
  let q:=lopRectInd (lopQueryGate [p] (dummyQuery d)) D.L.space.coords
  let J : List Nat→Nat:=fun F=>mass D.L.space (fun x=>q x*bInd (avoidGate D.L F x))
  let m:=mass D.L.space q
  have hh:=lopsided_query (selfLopsidedModel D) D.events ⟨D.eventND,fun _ h=>h⟩ (lopConflict D.L [p] (dummyQuery d)) m J
    (fun F T h=>mass_mono _ _ _ (fun x=>Nat.mul_le_mul_left _ (avoid_subset _ _ _ x h)))
    (fun T h=>literal_laminar_lop D.L [p] (dummyQuery d) T (fun e _ r _ _=>atomQuery_laminar D.L (fun _=>d) e r) h)
  have hf : D.events.filter (lopConflict D.L [p] (dummyQuery d))=clique D.L.support p D.events := by
    unfold clique
    apply List.filter_congr
    intro e _
    exact conflict_dummy_incident D.L p d e hdreal
  change J D.events*totalMass D.L.space D.L.space.coords*prod (fun e=>D.den e-D.num e) (D.events.filter (lopConflict D.L [p] (dummyQuery d)))≤
    m*Zmass D.L D.events*prod D.den (D.events.filter (lopConflict D.L [p] (dummyQuery d))) at hh
  rw [hf] at hh
  have he : q=atomIndicator p d := funext (conflict_dummy_query_eq D.L p d hp)
  have hj : J D.events=mass D.L.space (fun x=>bInd (avoidGate D.L D.events x)*atomIndicator p d x) := by
    unfold J
    rw [he]
    apply mass_congr
    intro x; ac_rfl
  have hm : m*coordMass D.L.space p=totalMass D.L.space D.L.space.coords*D.L.space.weight p d := by
    unfold m; rw [he]
    exact atom_mass_ratio D.L.space p d D.L.coordsND hp (D.L.atomsND p hp) hd
  let T:=totalMass D.L.space D.L.space.coords
  let Z:=Zmass D.L D.events
  let A:=prod (fun e=>D.den e-D.num e) (clique D.L.support p D.events)
  let B:=prod D.den (clique D.L.support p D.events)
  let C:=coordMass D.L.space p
  let b:=D.L.space.weight p d
  change J D.events*T*A≤m*Z*B at hh
  rw [←hj]
  change J D.events*C*A≤Z*b*B
  apply Nat.le_of_mul_le_mul_right _ D.L.massPos
  change (J D.events*C*A)*T≤(Z*b*B)*T
  calc
    _=(J D.events*T*A)*C := by ac_rfl
    _≤(m*Z*B)*C := Nat.mul_le_mul_right _ hh
    _=(m*C)*(Z*B) := by ac_rfl
    _=(T*b)*(Z*B) := by rw [hm]
    _=_ := by ac_rfl

#print axioms self_conflict_dummy_bound
end EP273.CliqueLLL
