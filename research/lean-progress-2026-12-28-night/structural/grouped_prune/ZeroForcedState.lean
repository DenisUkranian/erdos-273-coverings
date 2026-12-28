import GroupedForcedLookahead
namespace EP273.GroupedForcedLookahead
open EP273.PeriodicProjectionRatio EP273.PeriodicForcedPrune EP273.PeriodicGroupUnion EP273.PeriodicNodeBound EP273.FiniteFiberCounts EP273.RootGroupUnion
set_option autoImplicit false

private theorem false_of_count_zero (xs : List Nat) (p : Nat→Bool)
    (hz : count xs p = 0) : ∀x∈xs,p x=false := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    rw [count_cons] at hz
    intro x hx
    simp only [List.mem_cons] at hx
    cases hx with
    | inl h =>
      subst x
      cases hp:p a <;> simp [hp] at hz ⊢
    | inr h =>
      apply ih _ x h
      omega

/-- A zero-coverage compulsory choice leaves exactly the old live state,
on the full domain P, not merely a live count. -/
theorem zero_after_same (P L K d r : Nat) (f:Nat→Bool)
    (hL:L∣K) (hd:d∣K) (hz:classCount P L d r f=0) :
    ∀x<P, live K (after L d r f) x=live L f x := by
  intro x hx
  have h:=false_of_count_zero (List.range P) (fun x=>decide (x%d=r)&&live L f x) hz x (List.mem_range.mpr hx)
  rw [after_live L K d r f hL hd]
  cases a:live L f x <;> cases b:decide (x%d=r) <;> simp [a,b] at h ⊢

/-- Two zero choices have equal residual for ANY remaining actual class list. -/
theorem zero_choices_residual (P Q L K d r s k : Nat) (f:Nat→Bool)
    (ls:List Chosen) (hP:P=k*Q) (hLQ:L∣Q) (hdQ:d∣Q)
    (hL:L∣K) (hd:d∣K)
    (hr:classCount Q L d r f=0) (hs:classCount Q L d s f=0) :
    nodeResidual P L f (⟨d,r,EP273.RootSmoothReflection.T⟩::ls)=nodeResidual P L f (⟨d,s,EP273.RootSmoothReflection.T⟩::ls) := by
  rw [residual_after P L K d r f ls hL hd,residual_after P L K d s f ls hL hd]
  have hrP:=class_scale P Q L d r k f hP hLQ hdQ
  have hsP:=class_scale P Q L d s k f hP hLQ hdQ
  rw [hr,Nat.mul_zero] at hrP
  rw [hs,Nat.mul_zero] at hsP
  unfold nodeResidual
  have he:(List.range P).filter
      (fun x=>live K (after L d r f) x && !(ls.any (event x))) =
      (List.range P).filter
      (fun x=>live K (after L d s f) x && !(ls.any (event x))) := by
    apply List.filter_congr
    intro x hx
    rw [zero_after_same P L K d r f hL hd hrP x (List.mem_range.mp hx),zero_after_same P L K d s f hL hd hsP x (List.mem_range.mp hx)]
  change ((List.range P).filter _).length=((List.range P).filter _).length
  rw [he]
end EP273.GroupedForcedLookahead
#print axioms EP273.GroupedForcedLookahead.zero_choices_residual
