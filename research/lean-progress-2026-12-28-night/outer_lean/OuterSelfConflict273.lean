import OuterConflictLiteralModel273
namespace EP273.CliqueLLL
set_option autoImplicit false
set_option maxHeartbeats 0

/-- Self-consistent prices: rather than bound an event price by the
product of its original input caps, certify the actual base event mass
with the complete conflict factor product. This can be strictly stronger
when normalization or duplicated conflicts lowers the actual event mass.
No monotonicity of the price iteration is assumed. -/
structure SelfConflictPrices extends ConflictPrices where
  eventND : events.Nodup
  supportND : ∀ e,(L.support e).Nodup
  laminar : ∀ e f p,p∈L.support e→p∈L.support f→LaminarSets (localGate L e p) (localGate L f p)
  eventBudgetFull : ∀ e∈events,
    literalEventMass L e*den e*prod den (conflicts (literalConflict L) e events)≤
      totalMass L.space L.space.coords*num e*prod (fun f=>den f-num f) (conflicts (literalConflict L) e events)

theorem self_conflict_event_budget (D : SelfConflictPrices) (e : Nat) (he : e∈D.events) (F : List Nat)
    (hnd : F.Nodup) (hsub : ∀ f∈F,f∈D.events) :
    literalEventMass D.L e*D.den e*prod D.den (conflicts (literalConflict D.L) e F)≤
      totalMass D.L.space D.L.space.coords*D.num e*prod (fun f=>D.den f-D.num f) (conflicts (literalConflict D.L) e F) := by
  apply conflict_atom_subset (fun f=>D.den f-D.num f) D.den (conflicts (literalConflict D.L) e D.events)
    (conflicts (literalConflict D.L) e F) (literalEventMass D.L e) (totalMass D.L.space D.L.space.coords)
    (D.num e) (D.den e) (hnd.sublist List.filter_sublist)
  · intro f hf
    obtain ⟨h1,h2⟩:=List.mem_filter.mp hf
    exact List.mem_filter.mpr ⟨hsub f h1,h2⟩
  · exact fun _ _=>Nat.sub_le _ _
  · intro f _; have:=D.numLT f; omega
  · exact D.eventBudgetFull e he

theorem self_literal_event_lop (D : SelfConflictPrices) (e : Nat) (F : List Nat)
    (h : ∀ f∈F,literalConflict D.L e f=false) :
    literalJoint D.L e F*totalMass D.L.space D.L.space.coords≤literalEventMass D.L e*Zmass D.L F := by
  have hh:=literal_laminar_lop D.L (D.L.support e) (localGate D.L e) F
    (fun f hf p hp hpf=>D.laminar e f p hp hpf) h
  have he:=funext (literal_event_query_eq D.L e)
  rw [he] at hh
  exact hh

def selfLopsidedModel (D : SelfConflictPrices) : LopsidedModel where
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
  lop:=self_literal_event_lop D
  budget:=fun e he F hnd hsub _=>self_conflict_event_budget D e he F hnd hsub

theorem self_lopsided_avoid_positive (D : SelfConflictPrices) : 0<Zmass D.L D.events :=
  (lopsided_lll (selfLopsidedModel D) D.events ⟨D.eventND,fun _ h=>h⟩).1

theorem self_conflict_conditional_cap (D : SelfConflictPrices) (S : List Nat) (g : Nat→Nat→Bool)
    (hS : S.Nodup) (hSsub : ∀ p∈S,p∈D.L.space.coords)
    (hreal : ∀ p∈S,∀ y,g p y=true→y∈D.L.realAtoms p)
    (hlam : ∀ e p,p∈S→p∈D.L.support e→LaminarSets (g p) (localGate D.L e p)) :
    mass D.L.space (fun x=>lopRectInd (lopQueryGate S g) D.L.space.coords x*bInd (avoidGate D.L D.events x))*prod D.fDen S≤
      Zmass D.L D.events*prod (conflictAxisNum D.L D.fNum g) S := by
  let q:=lopRectInd (lopQueryGate S g) D.L.space.coords
  let J : List Nat→Nat := fun F=>mass D.L.space (fun x=>q x*bInd (avoidGate D.L F x))
  let m:=mass D.L.space q
  have hquery:=lopsided_query (selfLopsidedModel D) D.events ⟨D.eventND,fun _ h=>h⟩ (lopConflict D.L S g) m J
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

#print axioms self_lopsided_avoid_positive
#print axioms self_conflict_conditional_cap
end EP273.CliqueLLL
