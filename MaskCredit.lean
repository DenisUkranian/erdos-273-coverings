import Alignment
import RankTree

/-! Conditioning the alignment inequality on the live cells of a digit.
Their number determines an initial segment. Every discarded cell pays
a credit at the aligned price. -/
namespace EP273.Distortion.Alignment
set_option autoImplicit false
set_option maxHeartbeats 2000000

def compressedCost (labels : List Nat) (w b : Nat → Nat) (t j : Nat) : Nat :=
  wt labels (selectedWeight w (fun i => decide (j<b i))) - t

theorem splitCost (f : Nat → Nat) {k D : Nat} (le : k≤D) :
    wt (List.range k) f + wt (List.range (D-k)) (fun j => f (k+j)) =
    wt (List.range D) f := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.add_sub_cancel_left]
  clear le
  induction d with
  | zero => simp [wt]
  | succ d ih =>
    rw [List.range_succ,wtApp,← Nat.add_assoc,ih,Nat.add_succ,
      List.range_succ,wtApp]
    simp [wt]

theorem masked (xs labels : List Nat) (u w b : Nat → Nat)
    (hit : Nat → Nat → Bool) (live : Nat → Bool) (t D : Nat)
    (total : wt xs u ≤ D)
    (bound : ∀ i ∈ labels, wt xs (selectedWeight u (fun x => hit x i)) ≤ b i) :
    let k := wt xs (selectedWeight u live)
    wt xs (fun x => selectedWeight u live x * (wt labels (selectedWeight w (hit x)) - t)) +
      wt (List.range (D-k)) (fun j => compressedCost labels w b t (k+j)) ≤
    wt (List.range D) (compressedCost labels w b t) := by
  let k := wt xs (selectedWeight u live)
  have ok : k ≤ D := Nat.le_trans (count xs u live) total
  have minor (i : Nat) (hi : i ∈ labels) :
      wt xs (selectedWeight (selectedWeight u live) (fun x => hit x i)) ≤ b i := by
    apply Nat.le_trans _ (bound i hi)
    apply wtMono
    intro x _
    cases a : live x <;> cases c : hit x i <;> simp [selectedWeight,a,c]
  dsimp only
  rw [← splitCost (compressedCost labels w b t) ok]
  exact Nat.add_le_add_right (align xs labels (selectedWeight u live) w b hit t k
    (Nat.le_refl _) minor) _

end EP273.Distortion.Alignment
