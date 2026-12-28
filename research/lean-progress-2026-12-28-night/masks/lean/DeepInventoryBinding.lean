import DeepInventory
import SignedProfileCheck
namespace EP273.DeepInventoryBinding
open EP273.DeepInventory EP273.RootInventoryBinding EP273.RootGroupUnion EP273.RootSmoothReflection EP273.FiniteFiberCounts
set_option autoImplicit false
set_option maxHeartbeats 0
abbrev Selected := Info×Nat

def selection (ss : List Selected) (rs : List Info) (p : Info→Bool) : List Selected :=
  ss.filter (fun s=>decide (s.1∈rs)&&p s.1)

def chosen (ss : List Selected) (rs : List Info) (p : Info→Bool) (wt : Info→Nat) : List Chosen :=
  (selection ss rs p).map (fun s=>⟨s.1.m,s.2,wt s.1⟩)

theorem selection_mem (ss : List Selected) (rs : List Info) (p : Info→Bool) (s : Selected) :
    s∈selection ss rs p ↔ s∈ss ∧ s.1∈rs ∧ p s.1=true := by
  simp [selection,List.mem_filter]

theorem chosen_budget (ss : List Selected) (rs : List Info) (p : Info→Bool) (wt:Info→Nat)
    (hn:(ss.map Prod.fst).Nodup) :
    budget (chosen ss rs p wt)≤((rs.filter p).map wt).sum := by
  unfold budget chosen
  rw [List.map_map]
  let bs:=selection ss rs p
  have he : (bs.map (Chosen.w ∘ fun s:Selected=>⟨s.1.m,s.2,wt s.1⟩))=(bs.map Prod.fst).map wt := by rw [List.map_map];rfl
  change (bs.map (Chosen.w ∘ fun s:Selected=>⟨s.1.m,s.2,wt s.1⟩)).sum≤_
  rw [he]
  apply subset_sum_le
  · exact hn.sublist (List.Sublist.map Prod.fst List.filter_sublist)
  · intro a ha
    obtain ⟨s,hm,he⟩:=List.mem_map.mp ha
    subst a
    obtain ⟨_,hin,hp⟩:=(selection_mem ss rs p s).mp hm
    exact List.mem_filter.mpr ⟨hin,hp⟩

def activeChosen (s : Spec) (ss : List Selected) (b : Bucket) (i:Nat) : List Chosen :=
  chosen ss b.rs (fun a=>active s a i) Info.w

def newlyFrozenChosen (ss : List Selected) (b : Bucket) (j:Nat) : List Chosen :=
  chosen ss b.rs (fun a=>decide (a.freezeDepth=j)) Info.w

def rootFrozenChosen (ss : List Selected) (rs : List Info) (d:Nat) : List Chosen :=
  chosen ss rs (fun a=>decide (a.d0=d)) Info.w0

def laterFrozenChosen (ss : List Selected) (rs : List Info) (d:Nat) : List Chosen :=
  chosen ss rs (fun a=>decide (a.d7=d)) Info.w7

theorem active_budget (s : Spec) (ss : List Selected) (b : Bucket) (i:Nat)
    (hn:(ss.map Prod.fst).Nodup) : budget (activeChosen s ss b i)≤activeWeight s b.rs i :=
  chosen_budget ss b.rs _ _ hn

theorem newly_frozen_budget (ss : List Selected) (b : Bucket) (j:Nat)
    (hn:(ss.map Prod.fst).Nodup) : budget (newlyFrozenChosen ss b j)≤freezeWeight b.rs j :=
  chosen_budget ss b.rs _ _ hn

theorem root_frozen_budget (ss : List Selected) (rs : List Info) (d:Nat)
    (hn:(ss.map Prod.fst).Nodup) : budget (rootFrozenChosen ss rs d)≤rootFrozenWeight rs d :=
  chosen_budget ss rs _ _ hn

theorem later_frozen_budget (ss : List Selected) (rs : List Info) (d:Nat)
    (hn:(ss.map Prod.fst).Nodup) : budget (laterFrozenChosen ss rs d)≤laterFrozenWeight rs d :=
  chosen_budget ss rs _ _ hn

theorem active_geom (s : Spec) (ss : List Selected) (b : Bucket) (i P : Nat)
    (hb:bucketOK s b=true) (hi:i≤s.branch.length) (hP:period s i∣P)
    (hsel:∀ a∈ss,0<a.1.m ∧ a.2<a.1.m ∧ a.1.m∣P) :
    ∀ l∈activeChosen s ss b i,0<l.m ∧ l.r<l.m ∧ b.d∣l.m ∧ l.m.gcd (b.d.lcm (period s i))=b.d ∧ (period s i).lcm l.m∣P ∧ T*b.d≤l.w*l.m := by
  intro l hl
  obtain ⟨a,ha,he⟩:=List.mem_map.mp hl
  subst l
  obtain ⟨hm,hin,hact⟩:=(selection_mem ss b.rs _ a).mp ha
  simp only [bucketOK,Bool.and_eq_true,decide_eq_true_eq] at hb
  have hok:=List.all_eq_true.mp hb.1.2 a.1 hin
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hok
  have ha':i<a.1.freezeDepth ∧ a.1.m∉s.branch.take i:=of_decide_eq_true hact
  have hg:=active_geometry s a.1 i hok.1 hi (by omega) hok.2.2
  have hg' := geom_sound s a.1 a.1.d i hg.1
  obtain ⟨hp,hr,hmP⟩:=hsel a hm
  rw [hok.2.1] at hg' hg
  exact ⟨hp,hr,hg'.2.1,hg'.2.2.2,Nat.lcm_dvd hP hmP,hg.2⟩

theorem newly_frozen_geom (s:Spec) (ss:List Selected) (b:Bucket) (j P:Nat)
    (hb:bucketOK s b=true) (hj:j≤s.branch.length) (hP:period s j∣P)
    (hsel:∀ a∈ss,0<a.1.m ∧ a.2<a.1.m ∧ a.1.m∣P) :
    ∀ l∈newlyFrozenChosen ss b j,0<l.m ∧ l.r<l.m ∧ b.d∣l.m ∧ l.m.gcd (b.d.lcm (period s j))=b.d ∧ (period s j).lcm l.m∣P ∧ T*b.d≤l.w*l.m := by
  intro l hl
  obtain ⟨a,ha,he⟩:=List.mem_map.mp hl
  subst l
  obtain ⟨hm,hin,hact⟩:=(selection_mem ss b.rs _ a).mp ha
  simp only [bucketOK,Bool.and_eq_true,decide_eq_true_eq] at hb
  have hok:=List.all_eq_true.mp hb.1.2 a.1 hin
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hok
  have ha':a.1.freezeDepth=j:=of_decide_eq_true hact
  have hg:=active_geometry s a.1 j hok.1 hj (by omega) hok.2.2
  have hg':=geom_sound s a.1 a.1.d j hg.1
  obtain ⟨hp,hr,hmP⟩:=hsel a hm
  rw [hok.2.1] at hg' hg
  exact ⟨hp,hr,hg'.2.1,hg'.2.2.2,Nat.lcm_dvd hP hmP,hg.2⟩

theorem initial_frozen_geom (s:Spec) (ss:List Selected) (rs:List Info) (ws0 ws7:List (Nat×Nat)) (d P:Nat)
    (hb:rootFrozenOK s rs ws0 ws7=true) (hP:period s 0∣P)
    (hsel:∀ a∈ss,0<a.1.m ∧ a.2<a.1.m ∧ a.1.m∣P) :
    ∀ l∈rootFrozenChosen ss rs d,0<l.m ∧ l.r<l.m ∧ d∣l.m ∧ l.m.gcd (d.lcm (period s 0))=d ∧ (period s 0).lcm l.m∣P ∧ T*d≤l.w*l.m := by
  intro l hl
  obtain ⟨a,ha,he⟩:=List.mem_map.mp hl
  subst l
  obtain ⟨hm,hin,hact⟩:=(selection_mem ss rs _ a).mp ha
  simp only [rootFrozenOK,Bool.and_eq_true] at hb
  have hok:=List.all_eq_true.mp hb.1.1.1 a.1 hin
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hok
  have ha':a.1.d0=d:=of_decide_eq_true hact
  have hg:=frozen_geometry s a.1 hok.1 hok.2
  have hg':=geom_sound s a.1 a.1.d0 0 hg.1
  obtain ⟨hp,hr,hmP⟩:=hsel a hm
  rw [ha'] at hg' hg
  exact ⟨hp,hr,hg'.2.1,hg'.2.2.2,Nat.lcm_dvd hP hmP,hg.2.2.1⟩

theorem later_frozen_geom (s:Spec) (ss:List Selected) (rs:List Info) (ws0 ws7:List (Nat×Nat)) (d P:Nat)
    (hb:rootFrozenOK s rs ws0 ws7=true) (hP:period s 4∣P)
    (hsel:∀ a∈ss,0<a.1.m ∧ a.2<a.1.m ∧ a.1.m∣P) :
    ∀ l∈laterFrozenChosen ss rs d,0<l.m ∧ l.r<l.m ∧ d∣l.m ∧ l.m.gcd (d.lcm (period s 4))=d ∧ (period s 4).lcm l.m∣P ∧ T*d≤l.w*l.m := by
  intro l hl
  obtain ⟨a,ha,he⟩:=List.mem_map.mp hl
  subst l
  obtain ⟨hm,hin,hact⟩:=(selection_mem ss rs _ a).mp ha
  simp only [rootFrozenOK,Bool.and_eq_true] at hb
  have hok:=List.all_eq_true.mp hb.1.1.1 a.1 hin
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hok
  have ha':a.1.d7=d:=of_decide_eq_true hact
  have hg:=frozen_geometry s a.1 hok.1 hok.2
  have hg':=geom_sound s a.1 a.1.d7 4 hg.2.1
  obtain ⟨hp,hr,hmP⟩:=hsel a hm
  rw [ha'] at hg' hg
  exact ⟨hp,hr,hg'.2.1,hg'.2.2.2,Nat.lcm_dvd hP hmP,hg.2.2.2⟩
end EP273.DeepInventoryBinding
#print axioms EP273.DeepInventoryBinding.active_geom
#print axioms EP273.DeepInventoryBinding.newly_frozen_geom
#print axioms EP273.DeepInventoryBinding.initial_frozen_geom
#print axioms EP273.DeepInventoryBinding.later_frozen_geom
