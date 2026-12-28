import SignedRawForced
import ForcedLeafFast
namespace EP273.SignedRawFast
open EP273.SignedRawLeaf EP273.SignedRawForced EP273.ForcedLeafFast EP273.DeepInventory EP273.DeepNodePartition EP273.RootSmoothReflection EP273.RootGroupUnion
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
theorem force_eq_other (s:Spec) (fr:List Info) (i:Nat) (states:Nat→State) (d r:Nat) (p:Part) (h:targeted d p=false) :
    forceCharge s fr i states d r p=charge s fr i states p := by
  cases p <;> simp_all [targeted,forceCharge]
def baseCost (s:Spec) (bs:List Bucket) (fr:List Info) (ws0 ws7:List (Nat×Nat)) (i:Nat) (states:Nat→State) : Nat :=
  ((descriptors bs ws0 ws7 i).map (charge s fr i states)).sum
def baseOK (s:Spec) (bs:List Bucket) (ws0 ws7:List (Nat×Nat)) (i:Nat) : Bool :=
  (descriptors bs ws0 ws7 i).all (partOK s i)
def deltaOK (s:Spec) (bs:List Bucket) (fr:List Info) (i threshold:Nat) (states:Nat→State) (d r cost:Nat) : Bool :=
  decide (0<d∧d∣s.Q∧r<d) && rowPresent (states i) d &&
    decide (s.Q*(T/1000000)*threshold+68392*s.Q+cost+
       ((chosenBucket bs d).map (forceCharge s fr i states d r)).sum≤
       T*(states i).live+((chosenBucket bs d).map (charge s fr i states)).sum)
theorem forceOK_of_delta (s:Spec) (bs:List Bucket) (fr:List Info) (ws0 ws7:List (Nat×Nat)) (i threshold:Nat)
    (states:Nat→State) (d r cost:Nat)
    (hb:baseOK s bs ws0 ws7 i=true) (hcost:baseCost s bs fr ws0 ws7 i states=cost)
    (h:deltaOK s bs fr i threshold states d r cost=true) :
    forceOK s bs fr ws0 ws7 i threshold states d r=true := by
  simp only [deltaOK,Bool.and_eq_true,decide_eq_true_eq] at h
  simp only [forceOK,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨⟨hb,h.1.1⟩,h.1.2⟩,?_⟩
  have hh:=map_sum_delta (descriptors bs ws0 ws7 i) (forceCharge s fr i states d r) (charge s fr i states) (targeted d)
    (fun p _ hp=>force_eq_other s fr i states d r p hp)
  rw [targeted_desc] at hh
  unfold baseCost at hcost
  rw [hcost] at hh
  omega
theorem leafOK_of_base (s:Spec) (bs:List Bucket) (fr:List Info) (ws0 ws7:List (Nat×Nat)) (i threshold:Nat)
    (states:Nat→State) (cost:Nat) (hb:baseOK s bs ws0 ws7 i=true)
    (hcost:baseCost s bs fr ws0 ws7 i states=cost)
    (h:s.Q*(T/1000000)*threshold+68392*s.Q+cost≤T*(states i).live) :
    leafOK s bs fr ws0 ws7 i threshold states=true := by
  simp only [leafOK,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨hb,by rwa [←hcost] at h⟩
end EP273.SignedRawFast
#print axioms EP273.SignedRawFast.forceOK_of_delta
