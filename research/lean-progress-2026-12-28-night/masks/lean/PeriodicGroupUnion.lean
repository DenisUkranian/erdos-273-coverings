import PeriodicProjectionRatio
import RootGroupUnion
namespace EP273.PeriodicGroupUnion
open EP273.PeriodicProjectionRatio EP273.FiniteFiberCounts EP273.RootGroupUnion
set_option autoImplicit false
set_option maxHeartbeats 0
def groupLoss (P L:Nat) (f:Nat→Bool) (ls:List Chosen) : Nat :=
  count (List.range P) (fun x=>EP273.PeriodicProjectionRatio.live L f x&&ls.any (event x))
def fiberLoss (P L:Nat) (f:Nat→Bool) (d r:Nat) (ls:List Chosen) : Nat :=
  count (List.range P) (fun x=>(EP273.PeriodicProjectionRatio.live L f x&&ls.any (event x))&&decide (x%d=r))
theorem fiber_bucket (P L d r : Nat) (f:Nat→Bool) (ls : List Chosen) (hdm : ∀ l∈ls,d∣l.m) :
    fiberLoss P L f d r ls=count (List.range P) (fun x=>(bucket ls d r).any (fun l=>EP273.PeriodicProjectionRatio.live L f x&&event x l)) := by
  unfold fiberLoss
  apply congrArg (count (List.range P))
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,bucket_mem]
  constructor
  · rintro ⟨⟨hl,l,hls,hev⟩,hx⟩
    exact ⟨l,⟨hls,(event_project x d l (hdm l hls) hev).symm.trans hx⟩,hl,hev⟩
  · rintro ⟨l,⟨hls,hr⟩,hl,hev⟩
    exact ⟨⟨hl,l,hls,hev⟩,(event_project x d l (hdm l hls) hev).trans hr⟩

theorem fiber_union_bound (P L d r T : Nat) (f:Nat→Bool) (ls : List Chosen) (hL:0<L) (hd : 0<d)
    (hl : ∀ l∈ls,0<l.m ∧ l.r<l.m ∧ d∣l.m ∧ l.m.gcd (d.lcm L)=d ∧ L.lcm l.m∣P ∧ T*d≤l.w*l.m) :
    T*fiberLoss P L f d r ls≤classCount P L d r f*min T (budget (bucket ls d r)) := by
  have hcap : fiberLoss P L f d r ls≤classCount P L d r f := by
    unfold fiberLoss classCount
    apply count_mono
    intro x hx h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h ⊢
    exact ⟨h.2,h.1.1⟩
  have hub := count_any (List.range P) (bucket ls d r) (fun x l=>EP273.PeriodicProjectionRatio.live L f x&&event x l)
  rw [←fiber_bucket P L d r f ls (fun l h=> (hl l h).2.2.1)] at hub
  have hsum : T*fiberLoss P L f d r ls≤classCount P L d r f*budget (bucket ls d r) := by
    apply Nat.le_trans (Nat.mul_le_mul_left T hub)
    rw [sum_map_scale]
    unfold budget
    rw [sum_map_scale]
    apply sum_map_mono
    intro l h
    have hb := (bucket_mem ls d r l).mp h
    obtain ⟨hm,hr,hdm,hg,hP,hw⟩ := hl l hb.1
    have he : count (List.range P) (fun x=>EP273.PeriodicProjectionRatio.live L f x&&event x l)=classCount P L l.m l.r f := by
      unfold classCount
      apply congrArg (count (List.range P))
      funext x
      exact Bool.and_comm _ _
    rw [he,Nat.mul_comm (classCount P L d r f) l.w,←hb.2]
    exact weighted_projection P L l.m d l.r T l.w f hL hm hd hr hdm hg hP hw
  by_cases hv:T≤budget (bucket ls d r)
  · rw [Nat.min_eq_left hv]
    simpa [Nat.mul_comm] using (Nat.mul_le_mul_left T hcap)
  · rw [Nat.min_eq_right (by omega)]
    exact hsum

theorem group_union_bound (P L d T : Nat) (f:Nat→Bool) (ls : List Chosen) (hL:0<L) (hd : 0<d)
    (hl : ∀ l∈ls,0<l.m ∧ l.r<l.m ∧ d∣l.m ∧ l.m.gcd (d.lcm L)=d ∧ L.lcm l.m∣P ∧ T*d≤l.w*l.m) :
    T*groupLoss P L f ls≤((List.range d).map (fun r=>classCount P L d r f*min T (budget (bucket ls d r)))).sum := by
  have hp := partition_count (List.range P) d hd (fun x=>EP273.PeriodicProjectionRatio.live L f x&&ls.any (event x))
  change ((List.range d).map (fun r=>fiberLoss P L f d r ls)).sum=groupLoss P L f ls at hp
  rw [←hp,sum_map_scale]
  exact sum_map_mono _ _ _ (fun r _=>fiber_union_bound P L d r T f ls hL hd hl)
theorem ranktwo_group_union (P L d T v b1 b2 rep : Nat) (f:Nat→Bool) (ls:List Chosen)
    (hL:0<L) (hd:0<d) (hrep:rep<d) (hb:b2≤b1)
    (h1:∀r<d,classCount P L d r f≤b1) (h2:∀r<d,r≠rep→classCount P L d r f≤b2)
    (hl:∀l∈ls,0<l.m∧l.r<l.m∧d∣l.m∧l.m.gcd (d.lcm L)=d∧L.lcm l.m∣P∧T*d≤l.w*l.m)
    (hv:budget ls≤v) :
    T*groupLoss P L f ls≤b1*min v T+b2*(v-min v T) := by
  let wt:=fun r=>min T (budget (bucket ls d r))
  let rest:=(List.range d).filter (fun x=>decide (x≠rep))
  have hmem:rep∈List.range d:=List.mem_range.mpr hrep
  have hloss:=group_union_bound P L d T f ls hL hd hl
  change T*groupLoss P L f ls≤((List.range d).map (fun r=>classCount P L d r f*wt r)).sum at hloss
  rw [split_sum (List.range d) rep List.nodup_range hmem] at hloss
  have hbudget:((List.range d).map wt).sum≤v:=Nat.le_trans
    (sum_map_mono _ _ _ (fun r _=>Nat.min_le_right T (budget (bucket ls d r)))) (by rw [bucket_budget_partition d hd ls];exact hv)
  rw [split_sum (List.range d) rep List.nodup_range hmem] at hbudget
  let others:=rest.map (fun r=>(classCount P L d r f,wt r))
  have hmass:EP273.RankTwoBound.mass others=(rest.map wt).sum:=by simp [EP273.RankTwoBound.mass,others,List.map_map,Function.comp_def]
  have hweighted:EP273.RankTwoBound.weighted others=(rest.map (fun r=>classCount P L d r f*wt r)).sum:=by simp [EP273.RankTwoBound.weighted,others,List.map_map,Function.comp_def]
  have ho:∀p∈others,p.1≤b2:=by
    intro p hp
    obtain ⟨r,hr,rfl⟩:=List.mem_map.mp hp
    have hh: r<d∧r≠rep:=by simpa [rest] using hr
    exact h2 r hh.1 hh.2
  exact Nat.le_trans hloss (by rw [←hweighted];exact EP273.RankTwoBound.projectedGroup T v b1 b2 _ _ others hb (h1 rep hrep) (Nat.min_le_left T _) ho (by rwa [hmass]))
theorem max_group_union (P L d T v b : Nat) (f:Nat→Bool) (ls:List Chosen)
    (hL:0<L) (hd:0<d) (h1:∀r<d,classCount P L d r f≤b)
    (hl:∀l∈ls,0<l.m∧l.r<l.m∧d∣l.m∧l.m.gcd (d.lcm L)=d∧L.lcm l.m∣P∧T*d≤l.w*l.m)
    (hv:budget ls≤v) : T*groupLoss P L f ls≤b*v := by
  have hh:=ranktwo_group_union P L d T v b b 0 f ls hL hd hd (Nat.le_refl _) h1 (fun r hr _=>h1 r hr) hl hv
  rw [←Nat.mul_add,Nat.add_sub_of_le (Nat.min_le_left v T)] at hh
  exact hh
theorem frozen_descendant_charge (P L K d T v b:Nat) (f g:Nat→Bool) (ls:List Chosen)
    (hL:0<L) (hd:0<d) (hsub:∀x,EP273.PeriodicProjectionRatio.live K g x=true→EP273.PeriodicProjectionRatio.live L f x=true)
    (h1:∀r<d,classCount P L d r f≤b)
    (hl:∀l∈ls,0<l.m∧l.r<l.m∧d∣l.m∧l.m.gcd (d.lcm L)=d∧L.lcm l.m∣P∧T*d≤l.w*l.m)
    (hv:budget ls≤v) : T*groupLoss P K g ls≤b*v := by
  have hs:groupLoss P K g ls≤groupLoss P L f ls:=by
    unfold groupLoss
    apply count_mono
    intro x hx h
    obtain ⟨h1,h2⟩:=Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr ⟨hsub x h1,h2⟩
  exact Nat.le_trans (Nat.mul_le_mul_left T hs) (max_group_union P L d T v b f ls hL hd h1 hl hv)
end EP273.PeriodicGroupUnion
#print axioms EP273.PeriodicGroupUnion.ranktwo_group_union
#print axioms EP273.PeriodicGroupUnion.frozen_descendant_charge
