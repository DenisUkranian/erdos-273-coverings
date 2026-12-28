import SmoothFamilyBridge
import SignedRawStateBound
namespace EP273.SignedRawGood
open EP273.SmoothFamilyBridge EP273.SmoothBranchInduction EP273.PeriodicOrbitDensity EP273.DeepInventory EP273.DeepInventoryBinding EP273.DeepNodePartition EP273.RootGroupUnion EP273.SignedRawLeaf EP273.SignedRawForced EP273.RootSmoothReflection EP273.PeriodicNodeBound EP273.DeepCheckedCharges EP273.WideExactProfile EP273.WideNodeProfile EP273.PrimePowerCoordinates EP273.FiniteFiberCounts
set_option autoImplicit false
set_option maxHeartbeats 0
def allowedAt (s:Spec) (bs:List Bucket) (fr:List Info) (i E m:Nat) : Prop :=
  legal (allInfos bs fr) E m∧m∉s.branch.take i
theorem checked_leaf_good (fs:List (Nat×Nat)) (s:Spec) (k i E threshold:Nat) (bs:List Bucket) (fr:List Info)
    (ws0 ws7:List (Nat×Nat)) (states:Nat→State)
    (hi:i≤s.branch.length) (hP:2*axisProd fs=k*s.Q) (hE:34≤E)
    (hb:bs.all (bucketOK s)=true) (hf:rootFrozenOK s fr ws0 ws7=true)
    (hState:∀j≤i,semantic s.Q (states j) ∧ (states j).L=period s j)
    (hsub:∀j≤i,∀a∈(states j).cs,a∈(states i).cs)
    (h:leafOK s bs fr ws0 ws7 i threshold states=true) :
    good fs threshold (states i).cs (allowedAt s bs fr i E) := by
  intro xs hnd hx
  let P:=2*axisProd fs
  obtain ⟨ss,tail,hperm,hss,ht⟩:=split_family fs (allInfos bs fr) E xs (fun a ha=>⟨(hx a ha).1.1,(hx a ha).2⟩)
  obtain ⟨hn,htn⟩:=split_nodup ss tail xs hperm hnd (fun a ha=>(ht a ha).2.2.2.1)
  have hm:∀a∈ss,a.1∈allInfos bs fr∧a.1.m∉s.branch.take i:=by
    intro a ha
    obtain ⟨x,hx0,he⟩:=split_mod_member ss tail xs hperm a ha
    exact ⟨(hss a ha).1,by rw [←he];exact (hx x hx0).1.2⟩
  have hh:=checked_leaf_floor s P k i E threshold ss bs fr ws0 ws7 states tail hi hP hE hn hb hf hState hsub
    (fun a ha=>(hss a ha).2) hm htn (fun a ha=>ht a ha) h
  have hcy:∀a∈(states i).cs,0<a.1∧a.1∣(states i).L∧a.2<a.1:=(hState i (Nat.le_refl _)).1.2.2.1
  rw [(hState i (Nat.le_refl _)).2] at hcy
  rw [residual_split P (period s i) (states i).cs ss tail xs hcy (fun a ha=>(hss a ha).2.2.1) (fun a ha=>(ht a ha).2.1) hperm] at hh
  exact hh

theorem checked_forced_good (fs:List (Nat×Nat)) (s:Spec) (k i E threshold:Nat) (bs:List Bucket) (fr:List Info)
    (ws0 ws7:List (Nat×Nat)) (states:Nat→State) (d r:Nat) (v:Info)
    (hi:i≤s.branch.length) (hP:2*axisProd fs=k*s.Q) (hE:34≤E)
    (hb:bs.all (bucketOK s)=true) (hf:rootFrozenOK s fr ws0 ws7=true)
    (hState:∀j≤i,semantic s.Q (states j) ∧ (states j).L=period s j)
    (hsub:∀j≤i,∀a∈(states j).cs,a∈(states i).cs)
    (hd:keyOK fs (d,r)) (hr:r<d) (hv:v∈allInfos bs fr) (hm:v.m=d)
    (hw:v.w=T) (hact:active s v i=true) (hbin:∀b∈bs,b.d=d→v∈b.rs)
    (h:forceOK s bs fr ws0 ws7 i threshold states d r=true) :
    good fs threshold ((states i).cs++[(d,r)]) (fun m=>allowedAt s bs fr i E m∧m≠d) := by
  intro xs hnd hx
  let P:=2*axisProd fs
  obtain ⟨ss,tail,hperm,hss,ht⟩:=split_family fs (allInfos bs fr) E xs (fun a ha=>⟨(hx a ha).1.1.1,(hx a ha).2⟩)
  let vs:Selected:=(v,r)
  have hfront:chosenPairs (vs::ss) tail= (d,r)::chosenPairs ss tail:=by
    simp [chosenPairs,selectedPair,vs,hm]
  have hnorm:norm (d,r)=(d,r):=by simp [norm,Nat.mod_eq_of_lt hr]
  have hperm':(chosenPairs (vs::ss) tail).Perm (((d,r)::xs).map norm):=by
    rw [hfront,List.map_cons,hnorm];exact List.Perm.cons _ hperm
  have hxsnd:(((d,r)::xs).map Prod.fst).Nodup:=by
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,hnd⟩
    intro he
    obtain ⟨a,ha,he⟩:=List.mem_map.mp he
    exact (hx a ha).1.2 he
  obtain ⟨hn,htn⟩:=split_nodup (vs::ss) tail ((d,r)::xs) hperm' hxsnd (fun a ha=>(ht a ha).2.2.2.1)
  have hss':∀a∈vs::ss,a.1∈allInfos bs fr∧0<a.1.m∧a.2<a.1.m∧a.1.m∣P:=by
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact ⟨hv,by simpa [vs,hm] using hd.1,by simpa [vs,hm] using hr,by simpa [vs,hm] using key_dvd fs (d,r) hd⟩
    · exact hss a ha
  have hmem:∀a∈vs::ss,a.1∈allInfos bs fr∧a.1.m∉s.branch.take i:=by
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · have ha':=hact
      simp only [active,decide_eq_true_eq] at ha'
      exact ⟨hv,ha'.2⟩
    · obtain ⟨x,hx0,he⟩:=split_mod_member ss tail xs hperm a ha
      exact ⟨(hss a ha).1,by rw [←he];exact (hx x hx0).1.1.2⟩
  have hforce:∀ b∈bs,b.d=d→⟨d,r,T⟩∈activeChosen s (vs::ss) b i:=by
    intro b hb0 he
    unfold activeChosen chosen
    apply List.mem_map.mpr
    refine ⟨vs,?_,?_⟩
    · exact (selection_mem _ _ _ _).mpr ⟨by simp,hbin b hb0 he,hact⟩
    · simp [vs,hm,hw]
  have hh:=checked_forced_floor s P k i E threshold (vs::ss) bs fr ws0 ws7 states tail d r hi hP hE hn hb hf hState hsub
    (fun a ha=>(hss' a ha).2) hmem htn (fun a ha=>ht a ha) hforce h
  have hcy:∀a∈(states i).cs,0<a.1∧a.1∣(states i).L∧a.2<a.1:=(hState i (Nat.le_refl _)).1.2.2.1
  rw [(hState i (Nat.le_refl _)).2] at hcy
  rw [residual_split P (period s i) (states i).cs (vs::ss) tail ((d,r)::xs) hcy (fun a ha=>(hss' a ha).2.2.1) (fun a ha=>(ht a ha).2.1) hperm'] at hh
  simpa [List.append_assoc] using hh
end EP273.SignedRawGood
#print axioms EP273.SignedRawGood.checked_leaf_good
#print axioms EP273.SignedRawGood.checked_forced_good
