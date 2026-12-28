import PeriodicForcedPrune
import PeriodicNodeBound
namespace EP273.GroupedForcedLookahead
open EP273.PeriodicProjectionRatio EP273.PeriodicForcedPrune EP273.FiniteFiberCounts
open EP273.PeriodicGroupUnion EP273.PeriodicNodeBound EP273.RootGroupUnion EP273.Reduction EP273.RootSmoothReflection
set_option autoImplicit false
set_option maxHeartbeats 400000

/-- Exact actual intersection of two projected cylinders on the current live domain. -/
def overlapCount (P L d r m s : Nat) (f : Nat→Bool) : Nat :=
  count (List.range P) (fun x => (decide (x%m=s) && live L f x) && decide (x%d=r))

/-- The new count on EVERY other projection, not just the forced modulus,
is the old count minus the true live CRT intersection. -/
theorem after_other_count_add (P L K d r m s : Nat) (f : Nat→Bool)
    (hL:L∣K) (hd:d∣K) :
    classCount P K m s (after L d r f) + overlapCount P L d r m s f =
      classCount P L m s f := by
  unfold classCount overlapCount
  generalize List.range P = xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [count_cons,count_cons,count_cons,after_live L K d r f hL hd x]
    cases h1 : decide (x%m=s) <;> cases h2 : live L f x <;> cases h3 : decide (x%d=r) <;>
      simp [h1,h2,h3] <;> omega

theorem after_other_count (P L K d r m s : Nat) (f : Nat→Bool)
    (hL:L∣K) (hd:d∣K) :
    classCount P K m s (after L d r f) =
      classCount P L m s f-overlapCount P L d r m s f := by
  have h:=after_other_count_add P L K d r m s f hL hd
  omega

/-- Use one checked CRT cylinder to compute the intersection count. -/
theorem overlap_crt (P L d r m s z : Nat) (f : Nat→Bool)
    (h:∀x, (x%m=s ∧ x%d=r) ↔ x%(d.lcm m)=z) :
    overlapCount P L d r m s f=classCount P L (d.lcm m) z f := by
  unfold overlapCount classCount
  apply congrArg (count (List.range P))
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hm,hf⟩,hd⟩
    exact ⟨(h x).mp ⟨hm,hd⟩,hf⟩
  · rintro ⟨hz,hf⟩
    obtain ⟨hm,hd⟩:=(h x).mpr hz
    exact ⟨⟨hm,hf⟩,hd⟩

theorem overlap_empty (P L d r m s : Nat) (f : Nat→Bool)
    (h:∀x, ¬(x%m=s ∧ x%d=r)) :
    overlapCount P L d r m s f=0 := by
  unfold overlapCount
  have hh : (fun x=>(decide (x%m=s)&&live L f x)&&decide (x%d=r))=(fun _ : Nat=>false) := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨fun a=>False.elim (h x ⟨a.1.1,a.2⟩),fun e=>by cases e⟩
  rw [hh]
  simp [count]

/-- Removing the compulsory class and its label has precisely the same
actual residual as keeping the label and working on the old live set. -/
theorem residual_after (P L K d r : Nat) (f : Nat→Bool) (ls:List Chosen)
    (hL:L∣K) (hd:d∣K) :
    nodeResidual P L f (⟨d,r,T⟩::ls) = nodeResidual P K (after L d r f) ls := by
  unfold nodeResidual
  apply congrArg (count (List.range P))
  funext x
  rw [after_live L K d r f hL hd x]
  simp only [List.any_cons,event]
  cases a:live L f x <;> cases b:decide (x%d=r) <;> cases c:ls.any (event x) <;> simp [a,b,c]

/-- Count conservation, with the forced class removed once. -/
theorem live_after_add (P L K d r : Nat) (f : Nat→Bool) (hL:L∣K) (hd:d∣K) :
    count (List.range P) (live K (after L d r f)) + classCount P L d r f =
      count (List.range P) (live L f) := by
  unfold classCount
  generalize List.range P = xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [count_cons,count_cons,count_cons,after_live L K d r f hL hd x]
    cases a:live L f x <;> cases b:decide (x%d=r) <;> simp [a,b] <;> omega

/-- If the original projection remains valid through a later source
period, it also remains valid on every intermediary period dividing it.
This lets the same parent group inventory charge the lookahead state. -/
theorem projection_intermediate (m d K L:Nat)
    (hd:d∣m) (hL:L∣K) (h:m.gcd (d.lcm K)=d) :
    m.gcd (d.lcm L)=d := by
  apply Nat.dvd_antisymm
  · have hLC:d.lcm L∣d.lcm K:=Nat.lcm_dvd (Nat.dvd_lcm_left d K)
      (Nat.dvd_trans hL (Nat.dvd_lcm_right d K))
    have hdiv: m.gcd (d.lcm L) ∣ m.gcd (d.lcm K):=
      Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (Nat.dvd_trans (Nat.gcd_dvd_right _ _) hLC)
    rw [h] at hdiv
    exact hdiv
  · exact Nat.dvd_gcd hd (Nat.dvd_lcm_left d L)

/-- Source branch certificate using actual conditional charges for all
parent groups, rather than keeping their old unconditioned maxima.
The compulsory class is counted once and removed from the remaining
parts; all active/frozen/omitted group bounds can be supplied separately.
No change to the set of actual original labels is implicit. -/
theorem forced_all_group_floor (P Q L K d r k threshold v a : Nat)
    (f : Nat→Bool) (parts : List (List Chosen)) (charges:List Nat)
    (hP:P=k*Q) (hLQ:L∣Q) (hKQ:K∣Q) (hdQ:d∣Q) (hL:L∣K) (hd:d∣K)
    (hV:count (List.range Q) (live L f)=v)
    (ha:classCount Q L d r f=a)
    (hc:T*(parts.map (groupLoss P K (after L d r f))).sum≤k*charges.sum)
    (hmargin:Q*(T/1000000)*threshold+charges.sum+T*a≤T*v) :
    P*threshold≤1000000*nodeResidual P L f (⟨d,r,T⟩::parts.flatten) := by
  have hs:=Nat.le_trans (Nat.mul_le_mul_left T (union_parts P K (after L d r f) parts)) hc
  have hLive:=live_scale P Q L k f hP hLQ
  have hA:=class_scale P Q L d r k f hP hLQ hdQ
  rw [hV] at hLive
  rw [ha] at hA
  have hh:=live_after_add P L K d r f hL hd
  rw [hLive,hA] at hh
  have hfull:=Nat.mul_le_mul_left k hmargin
  simp only [Nat.mul_add] at hfull
  have e1:k*(T*v)=T*(k*v):=by ac_rfl
  have e2:k*(T*a)=T*(k*a):=by ac_rfl
  rw [e1,e2,←hh,Nat.mul_add] at hfull
  have hsp:=live_split P K (after L d r f) parts.flatten
  rw [hsp,Nat.mul_add] at hfull
  have hfloor:k*(Q*(T/1000000)*threshold)≤T*nodeResidual P K (after L d r f) parts.flatten:=by
    omega
  rw [residual_after P L K d r f parts.flatten hL hd]
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<1000000)
  have hq:1000000*(P*threshold)=k*(Q*(T/1000000)*threshold):=by
    rw [hP];change 1000000*(k*Q*threshold)=k*(Q*1000000*threshold);ac_rfl
  have ht2:∀a:Nat,1000000*(1000000*a)=T*a:=by intro a;rw [←Nat.mul_assoc];rfl
  rw [hq,ht2]
  exact hfloor
end EP273.GroupedForcedLookahead
#print axioms EP273.GroupedForcedLookahead.after_other_count
#print axioms EP273.GroupedForcedLookahead.overlap_crt
#print axioms EP273.GroupedForcedLookahead.residual_after
#print axioms EP273.GroupedForcedLookahead.projection_intermediate
#print axioms EP273.GroupedForcedLookahead.forced_all_group_floor
