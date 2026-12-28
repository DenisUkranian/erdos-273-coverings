import SmoothCheckedGood
namespace EP273.SmoothTreeHelpers
open EP273.SmoothCheckedGood EP273.SmoothBranchInduction EP273.PeriodicOrbitKey EP273.PrimePowerCoordinates
set_option autoImplicit false
set_option maxHeartbeats 0
theorem keyOK_from_Q (fs:List (Nat×Nat)) (Q k:Nat) (a:Nat×Nat)
    (hP:2*axisProd fs=k*Q) (ha:0<a.1∧a.1%2=0∧a.1∣Q) : keyOK fs a := by
  refine ⟨ha.1,ha.2.1,?_⟩
  obtain ⟨j,hj⟩:=ha.2.2
  have h2:a.1=2*(a.1/2):=by omega
  refine ⟨k*j,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (by decide:0<2)
  rw [hP,hj]
  have hh:=congrArg (fun n=>k*(n*j)) h2
  change k*(a.1*j)=k*((2*(a.1/2))*j) at hh
  rw [hh]
  ac_rfl
theorem representative_mem (k:Key) (h:check k=true) (r:Nat) : representative k r∈k.reps := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  have hr:r%k.period<k.reps.length:=by rw [h.1.1.2.2.2];exact Nat.mod_lt _ h.1.1.1
  unfold representative
  rw [List.getElem?_eq_getElem hr,Option.getD_some]
  exact List.getElem_mem _
theorem good_congr (fs:List (Nat×Nat)) (threshold:Nat) (prev p':List (Nat×Nat)) (a b:Nat→Prop)
    (h:prev=p') (he:∀m,a m↔b m) (hg:good fs threshold prev a) : good fs threshold p' b := by
  intro tail hn ht
  rw [←h]
  exact hg tail hn (fun u hu=>⟨(he u.1).mpr (ht u hu).1,(ht u hu).2⟩)
end EP273.SmoothTreeHelpers
#print axioms EP273.SmoothTreeHelpers.keyOK_from_Q
#print axioms EP273.SmoothTreeHelpers.representative_mem
