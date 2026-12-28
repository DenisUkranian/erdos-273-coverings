import SignedRawFast
namespace EP273.SignedRawScalar
open EP273.SignedRawFast EP273.SignedRawLeaf EP273.SignedRawForced EP273.SignedDirectState EP273.ForcedLeafFast EP273.DeepInventory EP273.DeepNodePartition EP273.RootSmoothReflection EP273.GridPrune
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem delta_scalar (s:Spec) (bs:List Bucket) (fr:List Info) (i threshold:Nat) (states:Nat→State)
    (d r cost:Nat) (b:Bucket) (w:EP273.SignedDirectState.Row) (v live:Nat)
    (hbucket:chosenBucket bs d=[Part.active b]) (hbd:b.d=d)
    (hw:rowAt s.Q (states i) d=w) (hv:EP273.DeepLeafChecker.vOf s fr i (Part.active b)=v)
    (hlive:(states i).live=live) (hpres:rowPresent (states i) d=true)
    (hd:0<d∧d∣s.Q∧r<d)
    (hm:s.Q*(T/1000000)*threshold+68392*s.Q+cost+forcedFee T v w.top w.second (exact w r)≤
        T*live+(w.top*min v T+w.second*(v-min v T))) :
    EP273.SignedRawFast.deltaOK s bs fr i threshold states d r cost=true := by
  simp only [EP273.SignedRawFast.deltaOK,Bool.and_eq_true,decide_eq_true_eq,hbucket,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
  refine ⟨⟨hd,hpres⟩,?_⟩
  simp only [forceCharge,hbd,if_pos,charge,EP273.DeepLeafChecker.depthOf,EP273.DeepLeafChecker.projectionOf,hw,hv,hlive]
  exact hm
end EP273.SignedRawScalar
#print axioms EP273.SignedRawScalar.delta_scalar
