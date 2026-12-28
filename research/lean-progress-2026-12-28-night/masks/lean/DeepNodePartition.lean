import DeepInventoryBinding
namespace EP273.DeepNodePartition
open EP273.DeepInventory EP273.DeepInventoryBinding EP273.RootGroupUnion EP273.PeriodicGroupUnion
set_option autoImplicit false
set_option maxHeartbeats 0
inductive Part where
  | active (b:Bucket)
  | froze (j:Nat) (b:Bucket)
  | initial (d:Nat)
  | later (d:Nat)

def descriptors (bs:List Bucket) (ws0 ws7:List (Nat×Nat)) (i:Nat) : List Part :=
  (bs.map Part.active) ++ ((List.range (i+1)).flatMap (fun j=>bs.map (Part.froze j))) ++
    (if i<4 then ws0.map (fun p=>Part.initial p.1) else ws7.map (fun p=>Part.later p.1))

def chosenPart (s:Spec) (ss:List Selected) (fr:List Info) (i:Nat) : Part→List Chosen
  | .active b=>activeChosen s ss b i
  | .froze j b=>newlyFrozenChosen ss b j
  | .initial d=>rootFrozenChosen ss fr d
  | .later d=>laterFrozenChosen ss fr d

def pair (l:Chosen) : Nat×Nat := (l.m,l.r)
def selectedPair (a:Selected) : Nat×Nat := (a.1.m,a.2)

theorem chosen_member (ss:List Selected) (rs:List Info) (p:Info→Bool) (wt:Info→Nat) (l:Chosen)
    (h:l∈chosen ss rs p wt) : ∃ a∈ss,pair l=selectedPair a := by
  obtain ⟨a,ha,he⟩:=List.mem_map.mp h
  exact ⟨a,((selection_mem ss rs p a).mp ha).1,he ▸ rfl⟩

theorem chosen_contains (ss:List Selected) (rs:List Info) (p:Info→Bool) (wt:Info→Nat) (a:Selected)
    (ha:a∈ss) (hin:a.1∈rs) (hp:p a.1=true) : ∃ l∈chosen ss rs p wt,pair l=selectedPair a := by
  exact ⟨⟨a.1.m,a.2,wt a.1⟩,List.mem_map.mpr ⟨a,(selection_mem ss rs p a).mpr ⟨ha,hin,hp⟩,rfl⟩,rfl⟩

theorem part_member (s:Spec) (ss:List Selected) (fr:List Info) (i:Nat) (p:Part) (l:Chosen)
    (h:l∈chosenPart s ss fr i p) : ∃ a∈ss,pair l=selectedPair a := by
  cases p <;> exact chosen_member _ _ _ _ l h

theorem selected_part (s:Spec) (ss:List Selected) (bs:List Bucket) (fr:List Info) (ws0 ws7:List (Nat×Nat)) (i:Nat)
    (hb:bs.all (bucketOK s)=true) (hf:rootFrozenOK s fr ws0 ws7=true)
    (a:Selected) (ha:a∈ss) (hin:a.1∈allInfos bs fr) (hn:a.1.m∉s.branch.take i) :
    ∃ p∈descriptors bs ws0 ws7 i,∃ l∈chosenPart s ss fr i p,pair l=selectedPair a := by
  simp only [allInfos,List.mem_append,List.mem_flatMap] at hin
  rcases hin with ⟨b,hbmem,hin⟩|hin
  · have hok:=List.all_eq_true.mp hb b hbmem
    simp only [bucketOK,Bool.and_eq_true,decide_eq_true_eq] at hok
    have hinfo:=List.all_eq_true.mp hok.1.2 a.1 hin
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hinfo
    by_cases hact:i<a.1.freezeDepth
    · refine ⟨Part.active b,?_,?_⟩
      · unfold descriptors
        exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨b,hbmem,rfl⟩))))
      · exact chosen_contains ss b.rs (fun a=>active s a i) Info.w a ha hin (by simp [active,hact,hn])
    · let j:=a.1.freezeDepth
      have hj:j<i+1:=by dsimp [j];omega
      refine ⟨Part.froze j b,?_,?_⟩
      · unfold descriptors
        apply List.mem_append.mpr;left;apply List.mem_append.mpr;right
        exact List.mem_flatMap.mpr ⟨j,List.mem_range.mpr hj,List.mem_map.mpr ⟨b,hbmem,rfl⟩⟩
      · exact chosen_contains ss b.rs (fun a=>decide (a.freezeDepth=j)) Info.w a ha hin (by simp [j])
  · simp only [rootFrozenOK,Bool.and_eq_true] at hf
    have hcov:=List.all_eq_true.mp hf.2 a.1 hin
    simp only [Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq] at hcov
    by_cases hi:i<4
    · obtain ⟨p,hp,he⟩:=hcov.1
      refine ⟨Part.initial p.1,?_,?_⟩
      · unfold descriptors;rw [if_pos hi];exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨p,hp,rfl⟩))
      · exact chosen_contains ss fr (fun a=>decide (a.d0=p.1)) Info.w0 a ha hin (by simp [he.symm])
    · obtain ⟨p,hp,he⟩:=hcov.2
      refine ⟨Part.later p.1,?_,?_⟩
      · unfold descriptors;rw [if_neg hi];exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨p,hp,rfl⟩))
      · exact chosen_contains ss fr (fun a=>decide (a.d7=p.1)) Info.w7 a ha hin (by simp [he.symm])

theorem all_parts_events (s:Spec) (ss:List Selected) (bs:List Bucket) (fr:List Info) (ws0 ws7:List (Nat×Nat)) (i:Nat)
    (hb:bs.all (bucketOK s)=true) (hf:rootFrozenOK s fr ws0 ws7=true)
    (hsel:∀ a∈ss,a.1∈allInfos bs fr ∧ a.1.m∉s.branch.take i) (x:Nat) :
    ((descriptors bs ws0 ws7 i).flatMap (chosenPart s ss fr i)).any (event x)=ss.any (fun a=>decide (x%a.1.m=a.2)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,List.mem_flatMap]
  constructor
  · rintro ⟨l,⟨p,hp,hl⟩,he⟩
    obtain ⟨a,ha,heq⟩:=part_member s ss fr i p l hl
    refine ⟨a,ha,?_⟩
    have hm:=congrArg Prod.fst heq
    have hr:=congrArg Prod.snd heq
    change l.m=a.1.m at hm
    change l.r=a.2 at hr
    simpa [event,hm,hr] using he
  · rintro ⟨a,ha,he⟩
    obtain ⟨p,hp,l,hl,heq⟩:=selected_part s ss bs fr ws0 ws7 i hb hf a ha (hsel a ha).1 (hsel a ha).2
    refine ⟨l,⟨p,hp,hl⟩,?_⟩
    have hm:=congrArg Prod.fst heq
    have hr:=congrArg Prod.snd heq
    change l.m=a.1.m at hm
    change l.r=a.2 at hr
    simpa [event,hm,hr] using he
end EP273.DeepNodePartition
#print axioms EP273.DeepNodePartition.all_parts_events
