import OuterConflictQueryCaps273
namespace EP273.CliqueLLL
set_option autoImplicit false
set_option maxHeartbeats 0

structure ConflictEventPrices extends ConflictPrices where
  eventND : events.Nodup
  supportND : ∀ e,(L.support e).Nodup
  laminar : ∀ e f p,p∈L.support e→p∈L.support f→LaminarSets (localGate L e p) (localGate L f p)
  eventPrice : ∀ e∈events,prod (conflictAxisNum L fNum (localGate L e)) (L.support e)*den e≤
    num e*prod fDen (L.support e)

def literalConflict (L : LiteralEvents) (e f : Nat) : Bool :=
  lopConflict L (L.support e) (localGate L e) f

theorem literal_Z_perm (L : LiteralEvents) (F T : List Nat) (h : F.Perm T) : Zmass L F=Zmass L T := by
  unfold Zmass
  apply mass_congr
  intro x
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [avoidGate,List.all_eq_true]
  exact ⟨fun h1 e he=>h1 e (h.mem_iff.mpr he),fun h1 e he=>h1 e (h.mem_iff.mp he)⟩

theorem literal_Z_split (L : LiteralEvents) (e : Nat) (F : List Nat) :
    Zmass L (e::F)+literalJoint L e F=Zmass L F := by
  unfold Zmass literalJoint mass
  rw [←expect_add]
  apply congrArg (fun f=>expect L.space L.space.coords f zeroAssignment)
  funext x
  change bInd (!eventGate L e x && avoidGate L F x)+bInd (eventGate L e x)*bInd (avoidGate L F x)=_
  cases eventGate L e x <;> cases avoidGate L F x <;> rfl

theorem literal_joint_subset (L : LiteralEvents) (e : Nat) (F T : List Nat) (h : ∀ f∈T,f∈F) :
    literalJoint L e F≤literalJoint L e T := by
  unfold literalJoint
  apply mass_mono
  intro x
  exact Nat.mul_le_mul_left _ (avoid_subset L F T x h)

theorem literal_event_query_eq (L : LiteralEvents) (e : Nat) (x : Assignment) :
    lopRectInd (lopQueryGate (L.support e) (localGate L e)) L.space.coords x=bInd (eventGate L e x) :=
  lop_query_support_eq L (L.support e) (localGate L e) x (L.supportCoords e)

theorem literal_event_lop (D : ConflictEventPrices) (e : Nat) (F : List Nat)
    (h : ∀ f∈F,literalConflict D.L e f=false) :
    literalJoint D.L e F*totalMass D.L.space D.L.space.coords≤literalEventMass D.L e*Zmass D.L F := by
  have hh:=literal_laminar_lop D.L (D.L.support e) (localGate D.L e) F
    (fun f hf p hp hpf=>D.laminar e f p hp hpf) h
  have he:=funext (literal_event_query_eq D.L e)
  rw [he] at hh
  exact hh

theorem literal_conflict_event_budget (D : ConflictEventPrices) (e : Nat) (he : e∈D.events) (F : List Nat)
    (hnd : F.Nodup) (hsub : ∀ f∈F,f∈D.events) :
    literalEventMass D.L e*D.den e*prod D.den (conflicts (literalConflict D.L) e F)≤
      totalMass D.L.space D.L.space.coords*D.num e*prod (fun f=>D.den f-D.num f) (conflicts (literalConflict D.L) e F) := by
  have h:=conflict_query_base_cap D.toConflictPrices (D.L.support e) F (localGate D.L e) (D.supportND e)
    (D.L.supportCoords e) hnd hsub (fun p _ y hy=>by simp [localGate,Bool.and_eq_true,List.contains_iff_mem] at hy; exact hy.1)
  have heq:=funext (literal_event_query_eq D.L e)
  rw [heq] at h
  let S:=D.L.support e
  let N:=conflicts (literalConflict D.L) e F
  let C:=prod D.fDen S
  let R:=prod (conflictAxisNum D.L D.fNum (localGate D.L e)) S
  let Tot:=totalMass D.L.space D.L.space.coords
  let B:=prod D.den N
  let A:=prod (fun f=>D.den f-D.num f) N
  let Z:=literalEventMass D.L e
  change Z*C*B≤Tot*R*A at h
  have hp:=D.eventPrice e he
  change R*D.den e≤D.num e*C at hp
  change Z*D.den e*B≤Tot*D.num e*A
  have hC : 0<C := prod_pos D.fDen S (fun p _=>D.fDenPos p)
  apply Nat.le_of_mul_le_mul_right _ hC
  change (Z*D.den e*B)*C≤(Tot*D.num e*A)*C
  calc
    _=(Z*C*B)*D.den e := by ac_rfl
    _≤(Tot*R*A)*D.den e := Nat.mul_le_mul_right _ h
    _=(R*D.den e)*(Tot*A) := by ac_rfl
    _≤(D.num e*C)*(Tot*A) := Nat.mul_le_mul_right _ hp
    _=_ := by ac_rfl

def literalLopsidedModel (D : ConflictEventPrices) : LopsidedModel where
  events:=D.events
  conflict:=literalConflict D.L
  total:=totalMass D.L.space D.L.space.coords
  Z:=Zmass D.L
  mass:=literalEventMass D.L
  joint:=literalJoint D.L
  num:=D.num
  den:=D.den
  totalPos:=D.L.massPos
  emptyZ:=literal_empty_Z D.L
  denPos:=fun e=>by have:=D.numLT e; omega
  numLT:=D.numLT
  Z_perm:=literal_Z_perm D.L
  split:=literal_Z_split D.L
  joint_mono:=literal_joint_subset D.L
  lop:=literal_event_lop D
  budget:=fun e he F hnd hsub _=>literal_conflict_event_budget D e he F hnd hsub

theorem literal_lopsided_avoid_positive (D : ConflictEventPrices) : 0<Zmass D.L D.events :=
  (lopsided_lll (literalLopsidedModel D) D.events ⟨D.eventND,fun _ h=>h⟩).1

theorem literal_conflict_conditional_cap (D : ConflictEventPrices) (S : List Nat) (g : Nat→Nat→Bool)
    (hS : S.Nodup) (hSsub : ∀ p∈S,p∈D.L.space.coords)
    (hreal : ∀ p∈S,∀ y,g p y=true→y∈D.L.realAtoms p)
    (hlam : ∀ e p,p∈S→p∈D.L.support e→LaminarSets (g p) (localGate D.L e p)) :
    mass D.L.space (fun x=>lopRectInd (lopQueryGate S g) D.L.space.coords x*bInd (avoidGate D.L D.events x))*prod D.fDen S≤
      Zmass D.L D.events*prod (conflictAxisNum D.L D.fNum g) S := by
  let q:=lopRectInd (lopQueryGate S g) D.L.space.coords
  let J : List Nat→Nat := fun F=>mass D.L.space (fun x=>q x*bInd (avoidGate D.L F x))
  let m:=mass D.L.space q
  have hquery:=lopsided_query (literalLopsidedModel D) D.events ⟨D.eventND,fun _ h=>h⟩ (lopConflict D.L S g) m J
    (fun F T h=>mass_mono _ _ _ (fun x=>Nat.mul_le_mul_left _ (avoid_subset _ _ _ x h)))
    (fun T h=>literal_laminar_lop D.L S g T (fun e _ p hp he=>hlam e p hp he) h)
  have hbase:=conflict_query_base_cap D.toConflictPrices S D.events g hS hSsub D.eventND (fun _ h=>h) hreal
  let N:=D.events.filter (lopConflict D.L S g)
  let A:=prod (fun e=>D.den e-D.num e) N
  let B:=prod D.den N
  let C:=prod D.fDen S
  let R:=prod (conflictAxisNum D.L D.fNum g) S
  let Tot:=totalMass D.L.space D.L.space.coords
  let Z:=Zmass D.L D.events
  change J D.events*Tot*A≤m*Z*B at hquery
  change m*C*B≤Tot*R*A at hbase
  change J D.events*C≤Z*R
  have hA : 0<A := prod_pos _ _ (fun e _=>by have:=D.numLT e; omega)
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos D.L.massPos hA)
  change (J D.events*C)*(Tot*A)≤(Z*R)*(Tot*A)
  calc
    _=(J D.events*Tot*A)*C := by ac_rfl
    _≤(m*Z*B)*C := Nat.mul_le_mul_right _ hquery
    _=(m*C*B)*Z := by ac_rfl
    _≤(Tot*R*A)*Z := Nat.mul_le_mul_right _ hbase
    _=_ := by ac_rfl

#print axioms literal_lopsided_avoid_positive
#print axioms literal_conflict_conditional_cap
end EP273.CliqueLLL
