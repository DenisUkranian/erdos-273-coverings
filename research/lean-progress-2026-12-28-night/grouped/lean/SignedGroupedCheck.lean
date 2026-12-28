import SignedGroupedTree
namespace EP273.SignedGroupedCheck
open EP273.SignedGroupedTree EP273.SignedRawGood EP273.SignedRawLeaf EP273.SignedRawForced EP273.SignedRawFast EP273.DeepInventory EP273.DeepNodePartition EP273.RootSmoothReflection EP273.SmoothBranchInduction EP273.SmoothTreeHelpers EP273.PeriodicOrbitKey EP273.PrimePowerCoordinates
set_option autoImplicit false
set_option maxHeartbeats 0
inductive Child where
  | forced (v:Info)
  | next (j:Nat)
inductive Action where
  | leaf
  | branch (key:Key) (children:List (Nat×Child))
structure Node where
  i : Nat
  cost : Nat
  action : Action

def childOK (s:Spec) (bs:List Bucket) (fr:List Info) (threshold n:Nat)
    (nodes:Nat→Node) (paths:Nat→Nat→State) (key:Key) (r:Nat) (child:Child) : Bool :=
  let i:=(nodes n).i
  let states:=paths n
  match child with
  | .forced v =>
    decide (r<key.m ∧ v∈allInfos bs fr ∧ v.m=key.m ∧ v.w=T) && active s v i &&
    bs.all (fun b=>decide (b.d≠key.m∨v∈b.rs)) &&
    deltaOK s bs fr i threshold states key.m r (nodes n).cost
  | .next j => decide (j<n∧(nodes j).i=i+1∧
    (paths j (nodes j).i).cs=(states i).cs++[(key.m,r)])

def nodeOK (s:Spec) (bs:List Bucket) (fr:List Info) (ws0 ws7:List (Nat×Nat))
    (threshold n:Nat) (nodes:Nat→Node) (paths:Nat→Nat→State) : Bool :=
  let node:=nodes n
  let i:=node.i
  let states:=paths n
  decide (i≤s.branch.length) && pathOK s i states && baseOK s bs ws0 ws7 i &&
    decide (baseCost s bs fr ws0 ws7 i states=node.cost) &&
    match node.action with
    | .leaf => decide (s.Q*(T/1000000)*threshold+68392*s.Q+node.cost≤T*(states i).live)
    | .branch key cs => decide (s.branch[i]?=some key.m) &&
      orbitOK s.Q (states i).cs key (cs.map Prod.fst) &&
      cs.all (fun x=>childOK s bs fr threshold n nodes paths key x.1 x.2)

theorem allowed_succ (s:Spec) (bs:List Bucket) (fr:List Info) (i E d:Nat)
    (h:s.branch[i]?=some d) (m:Nat) :
    allowedAt s bs fr (i+1) E m ↔ allowedAt s bs fr i E m ∧ m≠d := by
  unfold allowedAt
  rw [List.take_succ,h]
  simp [and_assoc,not_or]

def claim (fs:List (Nat×Nat)) (s:Spec) (bs:List Bucket) (fr:List Info)
    (threshold E:Nat) (nodes:Nat→Node) (paths:Nat→Nat→State) (n:Nat) : Prop :=
  good fs threshold (paths n (nodes n).i).cs (allowedAt s bs fr (nodes n).i E)

theorem node_sound (fs:List (Nat×Nat)) (hAxes:GoodAxes fs) (hN:0<axisProd fs)
    (s:Spec) (bs:List Bucket) (fr:List Info) (ws0 ws7:List (Nat×Nat)) (threshold E k n:Nat)
    (nodes:Nat→Node) (paths:Nat→Nat→State)
    (hP:2*axisProd fs=k*s.Q) (hE:34≤E)
    (hb:bs.all (bucketOK s)=true) (hf:rootFrozenOK s fr ws0 ws7=true)
    (hsem:∀j≤(nodes n).i,semantic s.Q (paths n j))
    (h:nodeOK s bs fr ws0 ws7 threshold n nodes paths=true)
    (ih:∀j<n,claim fs s bs fr threshold E nodes paths j) :
    claim fs s bs fr threshold E nodes paths n := by
  let i:=(nodes n).i
  let states:=paths n
  have hh := h
  unfold nodeOK at hh
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨⟨⟨⟨hi,hpath⟩,hbase⟩,hcost⟩,hact⟩:=hh
  have hs:=path_checked s i states hsem hpath
  have hsub:=path_subset s i states hpath
  unfold claim
  cases ha:(nodes n).action with
  | leaf =>
    rw [ha] at hact
    have hleaf:=leafOK_of_base s bs fr ws0 ws7 i threshold states (nodes n).cost hbase hcost (of_decide_eq_true hact)
    exact checked_leaf_good fs s k i E threshold bs fr ws0 ws7 states hi hP hE hb hf hs hsub hleaf
  | branch key cs =>
    rw [ha] at hact
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hact
    obtain ⟨⟨hbr,horbit⟩,hchildren⟩:=hact
    apply branch_good_checked fs hAxes hN s.Q k threshold hP (states i).cs (allowedAt s bs fr i E) key (cs.map Prod.fst) horbit
    intro r hr
    obtain ⟨x,hx,he⟩:=List.mem_map.mp hr
    rw [←he]
    have hc:=List.all_eq_true.mp hchildren x hx
    rcases x with ⟨r,child⟩
    cases child with
    | forced v =>
      simp only [childOK,Bool.and_eq_true,decide_eq_true_eq] at hc
      obtain ⟨⟨⟨⟨hr,hv,hm,hw⟩,hactive⟩,hbins⟩,hdelta⟩:=hc
      have hkey0:=horbit
      simp only [orbitOK,Bool.and_eq_true,decide_eq_true_eq] at hkey0
      have hkey:=keyOK_from_Q fs s.Q k (key.m,r) hP hkey0.1.1.2
      have hbin:∀b∈bs,b.d=key.m→v∈b.rs:=by
        intro b hb0 he
        have ht:=of_decide_eq_true (List.all_eq_true.mp hbins b hb0)
        exact ht.resolve_left (fun hn=>hn he)
      have hforce:=forceOK_of_delta s bs fr ws0 ws7 i threshold states key.m r (nodes n).cost hbase hcost hdelta
      exact checked_forced_good fs s k i E threshold bs fr ws0 ws7 states key.m r v hi hP hE hb hf hs hsub hkey hr hv hm hw hactive hbin hforce
    | next j =>
      simp only [childOK,decide_eq_true_eq] at hc
      obtain ⟨hj,hdepth,hcs⟩:=hc
      have hnext:=ih j hj
      unfold claim at hnext
      apply good_congr fs threshold (paths j (nodes j).i).cs _ _ _ hcs _ hnext
      intro m
      rw [hdepth]
      exact allowed_succ s bs fr i E key.m hbr m

theorem table_sound (count:Nat) (fs:List (Nat×Nat)) (hAxes:GoodAxes fs) (hN:0<axisProd fs)
    (s:Spec) (bs:List Bucket) (fr:List Info) (ws0 ws7:List (Nat×Nat)) (threshold E k:Nat)
    (nodes:Nat→Node) (paths:Nat→Nat→State)
    (hP:2*axisProd fs=k*s.Q) (hE:34≤E)
    (hb:bs.all (bucketOK s)=true) (hf:rootFrozenOK s fr ws0 ws7=true)
    (hsem:∀n<count,∀j≤(nodes n).i,semantic s.Q (paths n j))
    (hc:(List.range count).all (fun n=>nodeOK s bs fr ws0 ws7 threshold n nodes paths)=true) :
    ∀n<count,claim fs s bs fr threshold E nodes paths n := by
  refine registry_sound count _ (claim fs s bs fr threshold E nodes paths) hc ?_
  intro n hn hv hi
  exact node_sound fs hAxes hN s bs fr ws0 ws7 threshold E k n nodes paths hP hE hb hf (hsem n hn) hv hi
end EP273.SignedGroupedCheck
#print axioms EP273.SignedGroupedCheck.node_sound
#print axioms EP273.SignedGroupedCheck.table_sound
