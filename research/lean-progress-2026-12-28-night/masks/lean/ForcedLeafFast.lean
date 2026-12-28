import ForcedLeafChecker
namespace EP273.ForcedLeafFast
open EP273.DeepLeafChecker EP273.ForcedLeafChecker EP273.DeepInventory EP273.DeepNodePartition EP273.DeepCheckedCharges EP273.RootSmoothReflection EP273.RootGroupUnion EP273.GridPrune EP273.FiniteFiberCounts
set_option autoImplicit false
set_option maxHeartbeats 0
def targeted (d:Nat) : Part→Bool
  | .active b=>decide (b.d=d)
  | _=>false
theorem force_eq_other (s:Spec) (fr:List Info) (i:Nat) (states:Nat→State) (d r:Nat) (p:Part) (h:targeted d p=false) :
    forceCharge s fr i states d r p=charge s fr i states p := by
  cases p <;> simp_all [targeted,forceCharge]
theorem map_sum_delta {α:Type} (ps:List α) (f g:α→Nat) (b:α→Bool) (h:∀p∈ps,b p=false→f p=g p) :
    (ps.map f).sum+((ps.filter b).map g).sum=(ps.map g).sum+((ps.filter b).map f).sum := by
  induction ps with
  | nil=>rfl
  | cons p ps ih=>
    have h0:=ih (fun p hp=>h p (by simp [hp]))
    by_cases hb:b p=true
    · simp only [List.map_cons,List.sum_cons,List.filter_cons,hb,if_true]
      omega
    · have hn:b p=false:=by cases e:b p <;> simp_all
      have hp:=h p (by simp) hn
      simp only [List.map_cons,List.sum_cons,List.filter_cons,hn,Bool.false_eq_true,if_false]
      omega

def baseCost (s:Spec) (bs:List Bucket) (fr:List Info) (ws0 ws7:List (Nat×Nat)) (i:Nat) (states:Nat→State) : Nat :=
  ((descriptors bs ws0 ws7 i).map (charge s fr i states)).sum
def baseOK (s:Spec) (bs:List Bucket) (ws0 ws7:List (Nat×Nat)) (i:Nat) (states:Nat→State) : Bool :=
  (descriptors bs ws0 ws7 i).all (partOK s i states) && livePresent (states i)
def chosenBucket (bs:List Bucket) (d:Nat) : List Part := (bs.filter (fun b=>decide (b.d=d))).map Part.active
theorem targeted_desc (bs:List Bucket) (ws0 ws7:List (Nat×Nat)) (i d:Nat) :
    (descriptors bs ws0 ws7 i).filter (targeted d)=chosenBucket bs d := by
  unfold descriptors chosenBucket
  rw [List.filter_append,List.filter_append]
  have h1:((List.map Part.active bs).filter (targeted d))=List.map Part.active (bs.filter (fun b=>decide (b.d=d))) := by
    induction bs with
    | nil=>rfl
    | cons b bs ih=>
      simp only [List.map_cons,List.filter_cons,targeted,ih]
      split <;> rfl
  have h2:(((List.range (i+1)).flatMap (fun j=>bs.map (Part.froze j))).filter (targeted d))=[]:=by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a ha
    obtain ⟨hm,hc⟩:=List.mem_filter.mp ha
    obtain ⟨j,_,hj⟩:=List.mem_flatMap.mp hm
    obtain ⟨b,_,rfl⟩:=List.mem_map.mp hj
    simp [targeted] at hc
  have h3:((if i<4 then ws0.map (fun p=>Part.initial p.1) else ws7.map (fun p=>Part.later p.1)).filter (targeted d))=[]:=by
    split
    all_goals
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro a ha
      obtain ⟨hm,hc⟩:=List.mem_filter.mp ha
      obtain ⟨w,_,rfl⟩:=List.mem_map.mp hm
      simp [targeted] at hc
  rw [h1,h2,h3];simp

def deltaOK (s:Spec) (bs:List Bucket) (fr:List Info) (i threshold:Nat) (states:Nat→State) (d r cost:Nat) : Bool :=
  decide (0<d∧d∣s.Q∧r<d) && exactPresent (states i) d r &&
    decide (s.Q*(T/1000000)*threshold+68392*s.Q+cost+
       ((chosenBucket bs d).map (forceCharge s fr i states d r)).sum≤
       T*liveQ s (states i)+((chosenBucket bs d).map (charge s fr i states)).sum)
theorem forceOK_of_delta (s:Spec) (bs:List Bucket) (fr:List Info) (ws0 ws7:List (Nat×Nat)) (i threshold:Nat)
    (states:Nat→State) (d r cost:Nat)
    (hb:baseOK s bs ws0 ws7 i states=true) (hcost:baseCost s bs fr ws0 ws7 i states=cost)
    (h:deltaOK s bs fr i threshold states d r cost=true) :
    forceOK s bs fr ws0 ws7 i threshold states d r=true := by
  simp only [deltaOK,Bool.and_eq_true,decide_eq_true_eq] at h
  simp only [forceOK,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨⟨Bool.and_eq_true_iff.mp hb,h.1.1⟩,h.1.2⟩,?_⟩
  have hh:=map_sum_delta (descriptors bs ws0 ws7 i) (forceCharge s fr i states d r) (charge s fr i states) (targeted d)
    (fun p _ hp=>force_eq_other s fr i states d r p hp)
  rw [targeted_desc] at hh
  unfold baseCost at hcost
  rw [hcost] at hh
  omega
end EP273.ForcedLeafFast
#print axioms EP273.ForcedLeafFast.forceOK_of_delta
