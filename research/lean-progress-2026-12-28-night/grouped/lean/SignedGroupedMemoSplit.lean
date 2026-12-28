import SignedGroupedCompact
import SignedMemoLiteralState
namespace EP273.SignedGroupedMemoSplit
open EP273.SignedGroupedTree EP273.SignedGroupedCheck EP273.SignedGroupedCompact EP273.SignedChargeCompact EP273.SignedRawGood EP273.SignedRawLeaf EP273.SignedRawFast EP273.DeepInventory EP273.PrimePowerCoordinates EP273.RootSmoothReflection EP273.SignedMemoLiteralState EP273.SignedMemoVector EP273.SignedCompressedLiteralState
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def rawPath (Q:Nat) (table:Array Entry) (core:List (Nat×Nat)) (ds:Nat→Data) (ps:Nat→Nat→Nat) (n j:Nat) : State :=
  EP273.SignedMemoLiteralState.state Q table core (ds (ps n j))

theorem table_sound_split (count:Nat) (fs:List (Nat×Nat)) (hAxes:GoodAxes fs) (hN:0<axisProd fs)
    (s:Spec) (bs:List Bucket) (fr:List Info) (ws0 ws7:List (Nat×Nat)) (threshold E k mask packed:Nat)
    (table:Array Entry) (core:List (Nat×Nat)) (nodes:Nat→Node) (ds:Nat→Data) (ps:Nat→Nat→Nat) (fees:Nat→List Fee)
    (hP:2*axisProd fs=k*s.Q) (hE:34≤E)
    (hb:bs.all (bucketOK s)=true) (hf:rootFrozenOK s fr ws0 ws7=true)
    (hbase:∀i≤s.branch.length,baseOK s bs ws0 ws7 i=true)
    (hfees:∀i≤s.branch.length,compact s bs fr ws0 ws7 i=fees i)
    (hm:mask=EP273.Reduction.liveMask 720 core)
    (hcore:∀a∈core,a.1∈EP273.CoreTraceBinding.coreMods∧a.2<a.1)
    (hp:EP273.WidePackedProjection.encode EP273.RootSmoothReflection.H mask=packed)
    (ht:tableOK packed table=true)
    (hpaths:(List.range count).all (fun n=>(List.range ((nodes n).i+1)).all (fun j=>decide (ps n j<count)))=true)
    (hd:(List.range count).all (fun n=>EP273.SignedMemoLiteralState.checkState s.Q packed table core (ds n))=true)
    (hc:(List.range count).all (fun n=>nodeOKCompact s bs fr threshold n nodes (rawPath s.Q table core ds ps) fees)=true) :
    ∀n<count,claim fs s bs fr threshold E nodes (rawPath s.Q table core ds ps) n := by
  apply table_sound count fs hAxes hN s bs fr ws0 ws7 threshold E k nodes (rawPath s.Q table core ds ps) hP hE hb hf
  · intro n hn j hj
    have hh:=List.all_eq_true.mp hpaths n (List.mem_range.mpr hn)
    have h':ps n j<count:=of_decide_eq_true (List.all_eq_true.mp hh j (List.mem_range.mpr (by omega)))
    exact EP273.SignedMemoLiteralState.all_states_sound s.Q mask packed table core ds (List.range count) hm hcore hp ht hd _ (List.mem_range.mpr h')
  · apply List.all_eq_true.mpr
    intro n hn
    exact nodeOK_of_compact s bs fr ws0 ws7 threshold n nodes (rawPath s.Q table core ds ps) fees hbase hfees (List.all_eq_true.mp hc n hn)
end EP273.SignedGroupedMemoSplit
#print axioms EP273.SignedGroupedMemoSplit.table_sound_split
