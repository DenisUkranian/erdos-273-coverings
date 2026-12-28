import SignedGroupedPaths
import SignedChargeCompact
namespace EP273.SignedGroupedCompact
open EP273.SignedGroupedTree EP273.SignedGroupedCheck EP273.SignedGroupedPaths EP273.SignedChargeCompact EP273.SignedRawGood EP273.SignedRawLeaf EP273.SignedRawForced EP273.SignedRawFast EP273.DeepInventory EP273.DeepNodePartition EP273.RootSmoothReflection EP273.SmoothBranchInduction EP273.SmoothTreeHelpers EP273.PeriodicOrbitKey EP273.PrimePowerCoordinates
set_option autoImplicit false
set_option maxHeartbeats 0

def nodeOKCompact (s:Spec) (bs:List Bucket) (fr:List Info) (threshold n:Nat)
    (nodes:Nat→Node) (paths:Nat→Nat→State) (fees:Nat→List Fee) : Bool :=
  let node:=nodes n
  let i:=node.i
  let states:=paths n
  decide (i≤s.branch.length) && pathOK s i states &&
    decide (compactCost s.Q states (fees i)=node.cost) &&
    match node.action with
    | .leaf => decide (s.Q*(T/1000000)*threshold+68392*s.Q+node.cost≤T*(states i).live)
    | .branch key cs => decide (s.branch[i]?=some key.m) &&
      orbitOK s.Q (states i).cs key (cs.map Prod.fst) &&
      cs.all (fun x=>childOK s bs fr threshold n nodes paths key x.1 x.2)

theorem nodeOK_of_compact (s:Spec) (bs:List Bucket) (fr:List Info) (ws0 ws7:List (Nat×Nat))
    (threshold n:Nat) (nodes:Nat→Node) (paths:Nat→Nat→State) (fees:Nat→List Fee)
    (hb:∀i≤s.branch.length,baseOK s bs ws0 ws7 i=true)
    (hfees:∀i≤s.branch.length,compact s bs fr ws0 ws7 i=fees i)
    (h:nodeOKCompact s bs fr threshold n nodes paths fees=true) :
    nodeOK s bs fr ws0 ws7 threshold n nodes paths=true := by
  unfold nodeOKCompact at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hi,hp⟩,hcost⟩,hact⟩:=h
  have hh:=baseCost_compact s bs fr ws0 ws7 (nodes n).i (paths n)
  rw [hfees _ hi] at hh
  unfold nodeOK
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨⟨hi,hp⟩,hb _ hi⟩,hh.trans hcost⟩,hact⟩

theorem table_sound_compact (count:Nat) (fs:List (Nat×Nat)) (hAxes:GoodAxes fs) (hN:0<axisProd fs)
    (s:Spec) (bs:List Bucket) (fr:List Info) (ws0 ws7:List (Nat×Nat)) (threshold E k:Nat)
    (nodes:Nat→Node) (fallback:CertifiedState s.Q) (pathTable:List (List (CertifiedState s.Q)))
    (fees:Nat→List Fee) (hP:2*axisProd fs=k*s.Q) (hE:34≤E)
    (hb:bs.all (bucketOK s)=true) (hf:rootFrozenOK s fr ws0 ws7=true)
    (hbase:∀i≤s.branch.length,baseOK s bs ws0 ws7 i=true)
    (hfees:∀i≤s.branch.length,compact s bs fr ws0 ws7 i=fees i)
    (hc:(List.range count).all (fun n=>nodeOKCompact s bs fr threshold n nodes (getPath fallback pathTable) fees)=true) :
    ∀n<count,claim fs s bs fr threshold E nodes (getPath fallback pathTable) n := by
  apply table_sound count fs hAxes hN s bs fr ws0 ws7 threshold E k nodes (getPath fallback pathTable) hP hE hb hf
  · intro n hn j hj
    exact getPath_sound fallback pathTable n j
  · apply List.all_eq_true.mpr
    intro n hn
    exact nodeOK_of_compact s bs fr ws0 ws7 threshold n nodes (getPath fallback pathTable) fees hbase hfees (List.all_eq_true.mp hc n hn)
end EP273.SignedGroupedCompact
#print axioms EP273.SignedGroupedCompact.nodeOK_of_compact
#print axioms EP273.SignedGroupedCompact.table_sound_compact
