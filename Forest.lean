import Lifting

/-! A simultaneous overlap credit for any ordered list of selected moduli.
At each label even the union of all designated earlier hits can be deducted. -/
namespace EP273.Distortion
set_option autoImplicit false
set_option maxHeartbeats 3500000

def overlapAt (a : RS) (prior : Nat → List Nat) (w : Nat → Nat) (x m : Nat) :=
  if x%m=a m%m ∧ away a (prior m) x = false then w x else 0

def grossAt (a : RS) (w : Nat → Nat) (x m : Nat) :=
  if x%m=a m%m then w x else 0

theorem orderedUnion (a : RS) (s A : List Nat) (prior : Nat → List Nat)
    (w : Nat → Nat) (order : ∀ m ∈ s, ∀ n ∈ prior m, n ∈ s ∧ n<m) :
    wt (A.filter (fun x => !(away a s x))) w +
      wt s (fun m => wt A (fun x => overlapAt a prior w x m)) ≤
      wt s (fun m => wt A (fun x => grossAt a w x m)) := by
  let U := A.filter (fun x => !(away a s x))
  have fill (x : Nat) (hx : x ∈ U) : ∃ m ∈ s, x%m=a m%m := by
    apply Classical.byContradiction
    intro no
    have g : away a s x = true := List.all_eq_true.mpr
      (fun m hm => decide_eq_true (fun eq => no ⟨m,hm,eq⟩))
    have u := (List.mem_filter.mp hx).2
    simp [g] at u
  have count := countAt a U s prior w order fill
  apply Nat.le_trans (Nat.add_le_add_right count _)
  rw [← wtPlus]
  apply wtMono
  intro m _
  unfold capAt
  have le : wt U (fun x => chargeAt a prior w x m) ≤
      wt A (fun x => chargeAt a prior w x m) := by
    unfold U
    rw [← wtIndicator]
    apply wtMono
    intro x _
    split <;> omega
  apply Nat.le_trans (Nat.add_le_add_right le _)
  rw [← wtPlus]
  apply wtMono
  intro x _
  cases t : away a (prior m) x <;> simp [chargeAt,overlapAt,grossAt,t]

/-- A forest can have one lower-numbered parent per label. Every selected
edge earns its full intersection, even at a multiple hit. -/
theorem forestCredit (a : RS) (s A : List Nat) (parent : Nat → Nat)
    (w : Nat → Nat) :
    wt (A.filter (fun x => !(away a s x))) w +
    wt s (fun m => wt A (fun x =>
      if parent m ∈ s ∧ parent m < m ∧ x%m=a m%m ∧
          x%(parent m)=a (parent m)%(parent m) then w x else 0)) ≤
    wt s (fun m => wt A (fun x => grossAt a w x m)) := by
  let prior := fun m => if parent m ∈ s ∧ parent m < m then [parent m] else []
  have ord (m : Nat) (_ : m ∈ s) (n : Nat) (hn : n ∈ prior m) : n ∈ s ∧ n<m := by
    unfold prior at hn
    split at hn
    · rename_i h
      simpa [List.mem_singleton.mp hn] using h
    · simp at hn
  apply Nat.le_trans _ (orderedUnion a s A prior w ord)
  apply Nat.add_le_add_left
  apply wtMono
  intro m _
  apply wtMono
  intro x _
  split
  · rename_i h
    simp [overlapAt,h.2.2.1,prior,h.1,h.2.1,away,h.2.2.2]
  · exact Nat.zero_le _

end EP273.Distortion
