import OuterConflictFactors273
namespace EP273.CliqueLLL
set_option autoImplicit false
set_option maxHeartbeats 0

def conflictBadAt (L : LiteralEvents) (events : List Nat) (p y : Nat) : List Nat :=
  events.filter (fun e=>(L.support e).contains p && !localGate L e p y)

def conflictAxisNum (L : LiteralEvents) (fNum : Nat→Nat→Nat) (g : Nat→Nat→Bool) (p : Nat) : Nat :=
  nsum (fun y=>fNum p y*bInd (g p y)) (L.space.atoms p)

def conflictQueryAxisMass (L : LiteralEvents) (g : Nat→Nat→Bool) (p : Nat) : Nat :=
  nsum (fun y=>L.space.weight p y*bInd (g p y)) (L.space.atoms p)

structure ConflictPrices where
  L : LiteralEvents
  events : List Nat
  num : Nat→Nat
  den : Nat→Nat
  fNum : Nat→Nat→Nat
  fDen : Nat→Nat
  numLT : ∀ e,num e<den e
  fDenPos : ∀ p,0<fDen p
  coordMassPos : ∀ p∈L.space.coords,0<coordMass L.space p
  atomCap : ∀ p y,y∈L.realAtoms p→
    L.space.weight p y*fDen p*prod den (conflictBadAt L events p y)≤
    coordMass L.space p*fNum p y*prod (fun e=>den e-num e) (conflictBadAt L events p y)

theorem conflict_query_axis_cap (D : ConflictPrices) (g : Nat→Nat→Bool) (p : Nat) (chosen : List Nat)
    (hnd : chosen.Nodup) (hreal : ∀ y,g p y=true→y∈D.L.realAtoms p)
    (hsub : ∀ y∈D.L.space.atoms p,g p y=true→∀ e∈chosen,e∈conflictBadAt D.L D.events p y) :
    conflictQueryAxisMass D.L g p*D.fDen p*prod D.den chosen≤
      coordMass D.L.space p*conflictAxisNum D.L D.fNum g p*prod (fun e=>D.den e-D.num e) chosen := by
  let B:=D.fDen p*prod D.den chosen
  let A:=coordMass D.L.space p*prod (fun e=>D.den e-D.num e) chosen
  have hh:=nsum_mono (fun y=>D.L.space.weight p y*bInd (g p y)*B)
    (fun y=>D.fNum p y*bInd (g p y)*A) (D.L.space.atoms p) (fun y hy=>by
      cases h:g p y
      · simp [bInd,h]
      · have hcap:=conflict_atom_subset (fun e=>D.den e-D.num e) D.den (conflictBadAt D.L D.events p y) chosen
          (D.L.space.weight p y) (coordMass D.L.space p) (D.fNum p y) (D.fDen p)
          hnd (hsub y hy h) (fun _ _=>Nat.sub_le _ _) (fun e _=>by have:=D.numLT e; omega) (D.atomCap p y (hreal y h))
        simp only [h,bInd,if_true,Nat.mul_one]
        dsimp [A,B]
        calc
          _=D.L.space.weight p y*D.fDen p*prod D.den chosen := by ac_rfl
          _≤coordMass D.L.space p*D.fNum p y*prod (fun e=>D.den e-D.num e) chosen := hcap
          _=_ := by ac_rfl)
  rw [nsum_mul,nsum_mul] at hh
  change conflictQueryAxisMass D.L g p*B≤conflictAxisNum D.L D.fNum g p*A at hh
  calc
    _=conflictQueryAxisMass D.L g p*B := by unfold B; ac_rfl
    _≤conflictAxisNum D.L D.fNum g p*A := hh
    _=_ := by unfold A; ac_rfl

/-- Every conflict has a shared coordinate on which the two real
cylinders are disjoint (as tested on all actual atoms). -/
theorem conflict_witness (L : LiteralEvents) (S : List Nat) (g : Nat→Nat→Bool) (e : Nat)
    (h:lopConflict L S g e=true) :
    ∃ p∈S,p∈L.support e ∧ ∀ y∈L.space.atoms p,g p y=true→localGate L e p y=false := by
  obtain ⟨p,hp,hg⟩:=List.any_eq_true.mp h
  have h' : S.contains p=true ∧ (!((L.space.atoms p).any (fun y=>g p y && localGate L e p y)))=true := by simpa [Bool.and_eq_true] using hg
  refine ⟨p,List.contains_iff_mem.mp h'.1,hp,?_⟩
  intro y hy hg
  cases hl:localGate L e p y
  · rfl
  · have hb : (L.space.atoms p).any (fun y=>g p y && localGate L e p y)=true :=
      List.any_eq_true.mpr ⟨y,hy,by simp [hg,hl]⟩
    simp [hb] at h'

/-- Assign one owner axis per conflicting event. The base query rectangle
mass contains the full global conflict-factor product, with any overlap
between conflict axes harmless. No assumption on event independence. -/
theorem conflict_query_base_cap (D : ConflictPrices) (S F : List Nat) (g : Nat→Nat→Bool)
    (hS : S.Nodup) (hSsub : ∀ p∈S,p∈D.L.space.coords)
    (hF : F.Nodup) (hFsub : ∀ e∈F,e∈D.events)
    (hreal : ∀ p∈S,∀ y,g p y=true→y∈D.L.realAtoms p) :
    mass D.L.space (lopRectInd (lopQueryGate S g) D.L.space.coords)*prod D.fDen S*
      prod D.den (F.filter (lopConflict D.L S g))≤
    totalMass D.L.space D.L.space.coords*prod (conflictAxisNum D.L D.fNum g) S*
      prod (fun e=>D.den e-D.num e) (F.filter (lopConflict D.L S g)) := by
  classical
  let N:=F.filter (lopConflict D.L S g)
  have hwit : ∀ e∈N,∃ p∈S,p∈D.L.support e ∧ ∀ y∈D.L.space.atoms p,g p y=true→localGate D.L e p y=false :=
    fun e he=>conflict_witness D.L S g e (List.mem_filter.mp he).2
  let owner : Nat→Nat := fun e=>if h:e∈N then Classical.choose (hwit e h) else 0
  have hown : ∀ e∈N,owner e∈S ∧ owner e∈D.L.support e ∧
      ∀ y∈D.L.space.atoms (owner e),g (owner e) y=true→localGate D.L e (owner e) y=false := by
    intro e he
    simp only [owner,dif_pos he]
    exact Classical.choose_spec (hwit e he)
  let chosen : Nat→List Nat := fun p=>N.filter (fun e=>owner e==p)
  have hcaps : ∀ p∈S,conflictQueryAxisMass D.L g p*D.fDen p*prod D.den (chosen p)≤
    coordMass D.L.space p*conflictAxisNum D.L D.fNum g p*prod (fun e=>D.den e-D.num e) (chosen p) := by
    intro p hp
    apply conflict_query_axis_cap D g p (chosen p) ((hF.sublist List.filter_sublist).sublist List.filter_sublist) (hreal p hp)
    intro y hy hg e he
    obtain ⟨heN,hep⟩:=List.mem_filter.mp he
    have heq:owner e=p := by simpa using hep
    have ho:=hown e heN
    rw [heq] at ho
    apply List.mem_filter.mpr
    refine ⟨hFsub e (List.mem_filter.mp heN).1,?_⟩
    simp [List.contains_iff_mem,ho.2.1,ho.2.2 y hy hg]
  have hp:=prod_mono _ _ S hcaps
  simp only [prod_mul] at hp
  have hpd:=conflict_owner_product S N owner D.den hS (fun e he=>(hown e he).1)
  have hpa:=conflict_owner_product S N owner (fun e=>D.den e-D.num e) hS (fun e he=>(hown e he).1)
  change _*prod (fun p=>prod D.den (chosen p)) S≤_*prod (fun p=>prod (fun e=>D.den e-D.num e) (chosen p)) S at hp
  rw [hpd,hpa] at hp
  -- Treat the query as one additional literal rectangle, preserving the
  -- original product measure and real sets.
  let LQ : LiteralEvents := {D.L with support:=fun _=>S,cyl:=fun _=>g,supportCoords:=fun _=>hSsub}
  have hlocal : ∀ p∈S,∀ y,localGate LQ 0 p y=g p y := by
    intro p hp y
    cases h:g p y
    · simp [LQ,localGate,h]
    · have hr:=hreal p hp y h
      simp [LQ,localGate,h,List.contains_iff_mem,hr]
  have he : (fun x=>bInd (gateOver LQ 0 S x))=lopRectInd (lopQueryGate S g) D.L.space.coords := by
    funext x
    rw [lop_query_support_eq D.L S g x hSsub]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [gateOver,List.all_eq_true]
    constructor
    · intro h p hp; rw [←hlocal p hp]; exact h p hp
    · intro h p hp; rw [hlocal p hp]; exact h p hp
  have hsingle : ∀ p∈S,singleGateNum LQ 0 p=conflictQueryAxisMass D.L g p := by
    intro p hp
    unfold singleGateNum conflictQueryAxisMass nsum
    apply congrArg List.sum
    apply List.map_congr_left
    intro y _
    rw [hlocal p hp]
  have hm:=gate_mass_product LQ 0 S hS hSsub
  rw [he] at hm
  have hs : prod (singleGateNum LQ 0) S=prod (conflictQueryAxisMass D.L g) S := by
    exact Nat.le_antisymm (prod_mono _ _ _ (fun p hp=>Nat.le_of_eq (hsingle p hp)))
      (prod_mono _ _ _ (fun p hp=>Nat.le_of_eq (hsingle p hp).symm))
  rw [hs] at hm
  let Tot:=totalMass D.L.space D.L.space.coords
  let C:=prod (coordMass D.L.space) S
  let Y:=prod (conflictQueryAxisMass D.L g) S
  let Dn:=prod D.fDen S
  let R:=prod (conflictAxisNum D.L D.fNum g) S
  let NB:=prod D.den N
  let NA:=prod (fun e=>D.den e-D.num e) N
  let Z:=mass D.L.space (lopRectInd (lopQueryGate S g) D.L.space.coords)
  change Z*C=Tot*Y at hm
  change Y*Dn*NB≤C*R*NA at hp
  change Z*Dn*NB≤Tot*R*NA
  apply Nat.le_of_mul_le_mul_right _ (prod_pos _ _ (fun p hp=>D.coordMassPos p (hSsub p hp)))
  change (Z*Dn*NB)*C≤(Tot*R*NA)*C
  calc
    _=(Z*C)*Dn*NB := by ac_rfl
    _=(Tot*Y)*Dn*NB := by rw [hm]
    _=Tot*(Y*Dn*NB) := by ac_rfl
    _≤Tot*(C*R*NA) := Nat.mul_le_mul_left _ hp
    _=_ := by ac_rfl

#print axioms conflict_query_axis_cap
#print axioms conflict_query_base_cap
end EP273.CliqueLLL
