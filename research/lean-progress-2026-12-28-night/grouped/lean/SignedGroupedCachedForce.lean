import SignedGroupedSplit
namespace EP273.SignedGroupedCachedForce
open EP273.SignedGroupedTree EP273.SignedGroupedCheck EP273.SignedGroupedCompact EP273.SignedGroupedSplit EP273.SignedChargeCompact EP273.SignedRawGood EP273.SignedRawLeaf EP273.SignedRawFast EP273.DeepInventory EP273.PrimePowerCoordinates EP273.RootSmoothReflection EP273.SignedCompressedState EP273.PeriodicOrbitKey
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def forceStaticOK (bs:List Bucket) (fr:List Info) (v:Info) : Bool :=
  decide (v∈allInfos bs fr) && bs.all (fun b=>decide (b.d≠v.m∨v∈b.rs))

def childOKCached (s:Spec) (bs:List Bucket) (fr:List Info) (threshold n:Nat)
    (nodes:Nat→Node) (paths:Nat→Nat→State) (key:Key) (r:Nat) (child:Child) (reg:List Info) : Bool :=
  let i:=(nodes n).i
  let states:=paths n
  match child with
  | .forced v =>
    decide (r<key.m ∧ v∈reg ∧ v.m=key.m ∧ v.w=T) && active s v i &&
    deltaOK s bs fr i threshold states key.m r (nodes n).cost
  | .next j => decide (j<n∧(nodes j).i=i+1∧
    (paths j (nodes j).i).cs=(states i).cs++[(key.m,r)])

theorem childOK_of_cached (s:Spec) (bs:List Bucket) (fr:List Info) (threshold n:Nat)
    (nodes:Nat→Node) (paths:Nat→Nat→State) (key:Key) (r:Nat) (child:Child) (reg:List Info)
    (hreg:reg.all (forceStaticOK bs fr)=true)
    (h:childOKCached s bs fr threshold n nodes paths key r child reg=true) :
    childOK s bs fr threshold n nodes paths key r child=true := by
  cases child with
  | next j => exact h
  | forced v =>
    simp only [childOKCached,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨hr,hv,hm,hw⟩,ha⟩,hd⟩:=h
    have hh:=List.all_eq_true.mp hreg v hv
    simp only [forceStaticOK,Bool.and_eq_true,decide_eq_true_eq] at hh
    simp only [childOK,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨⟨⟨⟨hr,hh.1,hm,hw⟩,ha⟩,?_⟩,hd⟩
    simpa only [hm] using hh.2

def nodeOKCached (s:Spec) (bs:List Bucket) (fr:List Info) (threshold n:Nat)
    (nodes:Nat→Node) (paths:Nat→Nat→State) (fees:Nat→List Fee) (reg:List Info) : Bool :=
  let node:=nodes n
  let i:=node.i
  let states:=paths n
  decide (i≤s.branch.length) && pathOK s i states &&
    decide (compactCost s.Q states (fees i)=node.cost) &&
    match node.action with
    | .leaf => decide (s.Q*(T/1000000)*threshold+68392*s.Q+node.cost≤T*(states i).live)
    | .branch key cs => decide (s.branch[i]?=some key.m) &&
      orbitOK s.Q (states i).cs key (cs.map Prod.fst) &&
      cs.all (fun x=>childOKCached s bs fr threshold n nodes paths key x.1 x.2 reg)

theorem nodeOK_of_cached (s:Spec) (bs:List Bucket) (fr:List Info) (threshold n:Nat)
    (nodes:Nat→Node) (paths:Nat→Nat→State) (fees:Nat→List Fee) (reg:List Info)
    (hreg:reg.all (forceStaticOK bs fr)=true)
    (h:nodeOKCached s bs fr threshold n nodes paths fees reg=true) :
    nodeOKCompact s bs fr threshold n nodes paths fees=true := by
  unfold nodeOKCached at h
  unfold nodeOKCompact
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h ⊢
  obtain ⟨⟨⟨hi,hpath⟩,hcost⟩,ha⟩:=h
  refine ⟨⟨⟨hi,hpath⟩,hcost⟩,?_⟩
  cases hx:(nodes n).action with
  | leaf => simpa only [hx] using ha
  | branch key cs =>
    rw [hx] at ha
    simp only [Bool.and_eq_true] at ha ⊢
    exact ⟨ha.1,List.all_eq_true.mpr fun x hx=>childOK_of_cached s bs fr threshold n nodes paths key x.1 x.2 reg hreg (List.all_eq_true.mp ha.2 x hx)⟩
end EP273.SignedGroupedCachedForce
#print axioms EP273.SignedGroupedCachedForce.childOK_of_cached
#print axioms EP273.SignedGroupedCachedForce.nodeOK_of_cached
