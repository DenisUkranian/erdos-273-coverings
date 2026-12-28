import SignedRawGood
import SignedRawFast
import SmoothTreeHelpers
namespace EP273.SignedGroupedTree
open EP273.SignedRawGood EP273.SignedRawLeaf EP273.SignedRawForced EP273.SignedRawFast EP273.DeepInventory EP273.DeepNodePartition EP273.RootSmoothReflection EP273.SmoothBranchInduction EP273.SmoothTreeHelpers EP273.PeriodicOrbitKey EP273.PrimePowerCoordinates
set_option autoImplicit false
set_option maxHeartbeats 0

def pathOK (s:Spec) (i:Nat) (states:Nat→State) : Bool :=
  (List.range (i+1)).all fun j => decide ((states j).L=period s j) &&
    (states j).cs.all (fun a=>decide (a∈(states i).cs))

theorem path_checked (s:Spec) (i:Nat) (states:Nat→State)
    (hsem:∀ j≤i, semantic s.Q (states j)) (h:pathOK s i states=true) :
    ∀j≤i,semantic s.Q (states j) ∧ (states j).L=period s j := by
  intro j hj
  have hh:=List.all_eq_true.mp h j (List.mem_range.mpr (by omega))
  exact ⟨hsem j hj,of_decide_eq_true ((by simpa only [Bool.and_eq_true] using hh : decide ((states j).L=period s j)=true ∧ (states j).cs.all (fun a=>decide (a∈(states i).cs))=true)).1⟩

theorem path_subset (s:Spec) (i:Nat) (states:Nat→State) (h:pathOK s i states=true) :
    ∀j≤i,∀a∈(states j).cs,a∈(states i).cs := by
  intro j hj a ha
  have hh:=List.all_eq_true.mp h j (List.mem_range.mpr (by omega))
  exact of_decide_eq_true (List.all_eq_true.mp ((by simpa only [Bool.and_eq_true] using hh : decide ((states j).L=period s j)=true ∧ (states j).cs.all (fun a=>decide (a∈(states i).cs))=true)).2 a ha)

def prevOK (Q:Nat) (prev:List (Nat×Nat)) : Bool :=
  prev.all fun a => decide (0<a.1∧a.1%2=0∧a.1∣Q)

theorem prev_checked (fs:List (Nat×Nat)) (Q k:Nat) (prev:List (Nat×Nat))
    (hP:2*axisProd fs=k*Q) (h:prevOK Q prev=true) : ∀a∈prev,keyOK fs a := by
  intro a ha
  exact keyOK_from_Q fs Q k a hP (of_decide_eq_true (List.all_eq_true.mp h a ha))

def orbitOK (Q:Nat) (prev:List (Nat×Nat)) (key:Key) (rs:List Nat) : Bool :=
  check key && contextOK key prev && decide (0<key.m∧key.m%2=0∧key.m∣Q) &&
  prevOK Q prev && key.reps.all (fun r=>decide (r∈rs))

theorem branch_good_checked (fs:List (Nat×Nat)) (hAxes:GoodAxes fs) (hN:0<axisProd fs)
    (Q k threshold:Nat) (hP:2*axisProd fs=k*Q) (prev:List (Nat×Nat)) (allow:Nat→Prop)
    (key:Key) (rs:List Nat) (h:orbitOK Q prev key rs=true)
    (hc:∀r∈rs,good fs threshold (prev++[(key.m,r)]) (fun m=>allow m∧m≠key.m)) :
    good fs threshold prev allow := by
  simp only [orbitOK,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hkey,hctx⟩,hm⟩,hprev⟩,hrep⟩:=h
  have hk:=keyOK_from_Q fs Q k (key.m,0) hP hm
  apply branch_good fs hAxes hN threshold prev allow key hkey hctx hk.1 hk.2.1 hk.2.2 (prev_checked fs Q k prev hP hprev)
  intro r
  exact hc _ (of_decide_eq_true (List.all_eq_true.mp hrep _ (representative_mem key hkey r)))

/-- Bottom-up certificate registry: the computational check sees only entries and
indices; semantic proof uses strong induction, not a generated proof per node. -/
theorem registry_sound (n:Nat) (valid:Nat→Bool) (claim:Nat→Prop)
    (hall:(List.range n).all valid=true)
    (localSound:∀ i<n, valid i=true → (∀j<i,claim j) → claim i) :
    ∀ i<n,claim i := by
  intro i hi
  induction i using Nat.strongRecOn with
  | ind i ih =>
    exact localSound i hi (List.all_eq_true.mp hall i (List.mem_range.mpr hi))
      (fun j hj=>ih j hj (Nat.lt_trans hj hi))
end EP273.SignedGroupedTree
#print axioms EP273.SignedGroupedTree.path_checked
#print axioms EP273.SignedGroupedTree.path_subset
#print axioms EP273.SignedGroupedTree.branch_good_checked
#print axioms EP273.SignedGroupedTree.registry_sound
