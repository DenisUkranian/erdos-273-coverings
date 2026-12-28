import PeriodicNodeBound
namespace EP273.DeepCheckedCharges
open EP273.RootSmoothReflection EP273.RootGroupUnion EP273.DeepInventory EP273.DeepInventoryBinding EP273.DeepNodePartition EP273.WideNodeProfile EP273.PeriodicProjectionRatio EP273.PeriodicNodeBound
set_option autoImplicit false
set_option maxHeartbeats 0

def topQ (Q L d:Nat) (w:EP273.WideNodeProfile.Row) : Nat := w.top*(Q/(L.lcm d))
def secondQ (Q L d:Nat) (w:EP273.WideNodeProfile.Row) : Nat := (if L.gcd d<d then w.top else w.second)*(Q/(L.lcm d))
def rankFee (Q L d v:Nat) (w:EP273.WideNodeProfile.Row) : Nat := topQ Q L d w*min v T+secondQ Q L d w*(v-min v T)

theorem packed_group_bounds (Q L d:Nat) (cs:List (Nat×Nat)) (rows:List EP273.WideNodeProfile.Row) (h:stateOK L cs rows=true) (w:EP273.WideNodeProfile.Row) (hw:w∈rows)
    (hd:0<d) (hLQ:L∣Q) (hdQ:d∣Q) (hg:w.d=L.gcd d) :
    w.rep<d ∧ secondQ Q L d w≤topQ Q L d w ∧
    (∀r<d,classCount Q L d r (alive cs)≤topQ Q L d w) ∧
    ∀r<d,r≠w.rep→classCount Q L d r (alive cs)≤secondQ Q L d w := by
  have hh:=source_group_bound Q L d cs rows h w hw hd (Nat.lcm_dvd hLQ hdQ) hg
  refine ⟨hh.1,?_,hh.2.1,hh.2.2⟩
  unfold secondQ topQ
  apply Nat.mul_le_mul_right
  split
  · exact Nat.le_refl _
  · exact (state_row_sound L cs rows h w hw).2.1

theorem active_source_charge (s:Spec) (P k i:Nat) (ss:List Selected) (b:Bucket) (cs:List (Nat×Nat))
    (rows:List EP273.WideNodeProfile.Row) (w:EP273.WideNodeProfile.Row) (hw:w∈rows) (hn:(ss.map Prod.fst).Nodup)
    (hb:bucketOK s b=true) (hi:i≤s.branch.length) (hP:P=k*s.Q) (hLQ:period s i∣s.Q)
    (hd:0<b.d) (hdQ:b.d∣s.Q) (hg:w.d=(period s i).gcd b.d)
    (hState:stateOK (period s i) cs rows=true)
    (hsel:∀a∈ss,0<a.1.m∧a.2<a.1.m∧a.1.m∣P) :
    T*EP273.PeriodicGroupUnion.groupLoss P (period s i) (alive cs) (activeChosen s ss b i)≤
      k*rankFee s.Q (period s i) b.d (activeWeight s b.rs i) w := by
  have hL:0<period s i:=by simp only [stateOK,Bool.and_eq_true,decide_eq_true_eq] at hState;exact hState.1.1.1
  obtain ⟨hr,hle,h1,h2⟩:=packed_group_bounds s.Q (period s i) b.d cs rows hState w hw hd hLQ hdQ hg
  exact scaled_ranktwo P s.Q (period s i) b.d k (activeWeight s b.rs i) _ _ w.rep (alive cs) _ hP hLQ hdQ hL hd hr hle h1 h2
    (active_geom s ss b i P hb hi (by rw [hP];exact Nat.dvd_mul_left_of_dvd hLQ k) hsel) (active_budget s ss b i hn)

theorem alive_period (L:Nat) (cs:List (Nat×Nat)) (h:∀a∈cs,a.1∣L) (x:Nat) :
    EP273.PeriodicProjectionRatio.live L (alive cs) x=alive cs x := by
  unfold EP273.PeriodicProjectionRatio.live alive
  have hh:(cs.any (fun a=>decide (x%L%a.1=a.2)))=cs.any (fun a=>decide (x%a.1=a.2)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    constructor
    · rintro ⟨a,ha,he⟩;exact ⟨a,ha,by simpa [Nat.mod_mod_of_dvd x (h a ha)] using he⟩
    · rintro ⟨a,ha,he⟩;exact ⟨a,ha,by simpa [Nat.mod_mod_of_dvd x (h a ha)] using he⟩
  rw [hh]

theorem prefix_live_subset (L K:Nat) (old new:List (Nat×Nat)) (hOld:∀a∈old,a.1∣L) (hNew:∀a∈new,a.1∣K)
    (hsub:∀a∈old,a∈new) : ∀x,EP273.PeriodicProjectionRatio.live K (alive new) x=true→EP273.PeriodicProjectionRatio.live L (alive old) x=true := by
  intro x hx
  rw [alive_period K new hNew x] at hx
  rw [alive_period L old hOld x]
  unfold alive at hx ⊢
  have hh:old.any (fun a=>decide (x%a.1=a.2))=false := by
    cases e:old.any (fun a=>decide (x%a.1=a.2))
    · rfl
    · obtain ⟨a,ha,he⟩:=List.any_eq_true.mp e
      have hn:new.any (fun a=>decide (x%a.1=a.2))=true:=List.any_eq_true.mpr ⟨a,hsub a ha,he⟩
      simp [hn] at hx
  simp [hh]

/-- A checked ancestor profile supplies a frozen source charge in any
later state containing the ancestor's chosen cylinders. -/
theorem source_frozen_charge (P Q L K d k v:Nat) (old new:List (Nat×Nat)) (rows:List EP273.WideNodeProfile.Row) (w:EP273.WideNodeProfile.Row) (hw:w∈rows)
    (ls:List Chosen) (hState:stateOK L old rows=true) (hP:P=k*Q) (hLQ:L∣Q) (hd:0<d) (hdQ:d∣Q) (hg:w.d=L.gcd d)
    (hNew:∀a∈new,a.1∣K) (hsub:∀a∈old,a∈new)
    (hl:∀l∈ls,0<l.m∧l.r<l.m∧d∣l.m∧l.m.gcd (d.lcm L)=d∧L.lcm l.m∣P∧T*d≤l.w*l.m)
    (hv:budget ls≤v) : T*EP273.PeriodicGroupUnion.groupLoss P K (alive new) ls≤k*(topQ Q L d w*v) := by
  have hOld:∀a∈old,a.1∣L := by
    intro a ha
    simp only [stateOK,Bool.and_eq_true,decide_eq_true_eq] at hState
    have hh:(0<a.1∧a.1∣L∧a.2<a.1):=of_decide_eq_true (List.all_eq_true.mp hState.1.2 a ha)
    exact hh.2.1
  have hL:0<L:=by simp only [stateOK,Bool.and_eq_true,decide_eq_true_eq] at hState;exact hState.1.1.1
  have hh:=packed_group_bounds Q L d old rows hState w hw hd hLQ hdQ hg
  exact scaled_frozen P Q L K d k v _ (alive old) (alive new) ls hP hLQ hdQ hL hd (prefix_live_subset L K old new hOld hNew hsub) hh.2.2.1 hl hv
end EP273.DeepCheckedCharges
#print axioms EP273.DeepCheckedCharges.active_source_charge
#print axioms EP273.DeepCheckedCharges.source_frozen_charge
