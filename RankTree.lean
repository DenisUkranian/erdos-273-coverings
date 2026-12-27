import Sift
/-! A partition checker for the adaptive estimates. The prices at individual
leaves, the tail bound, and the initial density remain explicit hypotheses. -/
namespace EP273.RankTree
open Distortion
set_option autoImplicit false

structure Cell where
  start : Nat
  width : Nat
  charge : Nat

def valid (stop budget : Nat) : Nat → List Cell → Bool
  | x, [] => x == stop
  | x, a::t => (a.start == x) && decide (0 < a.width) &&
      decide (a.charge ≤ budget) && valid stop budget (x + a.width) t

def contains (a : Cell) (y : Nat) : Prop :=
  a.start ≤ y ∧ y < a.start + a.width

theorem hit (s : List Cell) (stop budget x y : Nat)
    (ok : valid stop budget x s = true) (lo : x ≤ y) (hi : y < stop) :
    ∃ a ∈ s, contains a y ∧ a.charge ≤ budget := by
  induction s generalizing x with
  | nil =>
    simp only [valid,beq_iff_eq] at ok
    omega
  | cons a s ih =>
    simp only [valid,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨eq,_⟩,bound⟩,rest⟩ := ok
    by_cases h : y < x+a.width
    · exact ⟨a,List.mem_cons_self,⟨by omega,by omega⟩,bound⟩
    obtain ⟨b,hb,z⟩ := ih _ rest (by omega)
    exact ⟨b,List.mem_cons_of_mem _ hb,z⟩

/-- The selected row only needs to dominate losses on its own codes. -/
theorem exclude (s : List Cell) (stop budget later : Nat)
    (ok : valid stop budget 0 s = true) (strict : budget + later < 96200000000000)
    (a : Nat → Int) (l : List Nat) (L : Nat) (t : List Step)
    (lp : 0<L) (dv : ∀ m ∈ l, m ∣ L) (legalSteps : legal L t)
    (lower : 481*L ≤ 5000*missed (fun m => (a m % (m : Int)).toNat) l L)
    (code : Nat) (range : code < stop)
    (upper : ∀ b ∈ s, contains b code →
      10^15 * totalLoss (fun m => (a m % (m : Int)).toNat) l L t ≤
        (b.charge + later)*(L*Distortion.scale t)) :
    ¬coversZ a (l ++ labels t) := by
  intro cv
  obtain ⟨b,hb,inside,cap⟩ := hit s stop budget 0 code ok (Nat.zero_le _) range
  have w := upper b hb inside
  unfold totalLoss at w
  rw [coverLoss _ _ _ _ dv legalSteps (restrictNat a _ cv)] at w
  have h := Nat.mul_le_mul_right (Distortion.scale t) lower
  rw [Nat.mul_assoc,Nat.mul_assoc 5000] at h
  have z := Nat.mul_lt_mul_of_pos_right
    (show b.charge + later < 96200000000000 by omega)
    (Nat.mul_pos lp (Distortion.scalePos _ _ legalSteps))
  omega

end EP273.RankTree
