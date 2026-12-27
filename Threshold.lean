import SmoothBands
import DivisorAverage

/-! Specialize the comparisons to the independent 481/5000 calculation.
Both the lower and upper estimates remain explicit hypotheses. -/
namespace EP273.Distortion
set_option autoImplicit false

theorem count13093 (a : Nat → Int) (l : List Nat) (L : Nat) (t : List Step)
    (pos : 0<L) (dv : ∀ m ∈ l, m ∣ L) (ok : legal L t)
    (cv : coversZ a (l ++ labels t))
    (init : 481 * L ≤ 5000 * missed (fun m => (a m % (m : Int)).toNat) l L)
    (bill : Fees.comparison (fun m => (a m % (m : Int)).toNat) l L t) :
    13093 ≤ (labels t).length := by
  unfold Fees.comparison totalLoss at bill
  rw [coverLoss _ _ _ _ dv ok (restrictNat a _ cv)] at bill
  have j := Nat.mul_le_mul_right (scale t) init
  rw [Nat.mul_assoc,Nat.mul_assoc 5000] at j
  have h : 9620000000000 * (L * scale t) ≤
      (8572573531002 + 80000000 * (labels t).length) * (L * scale t) := by omega
  have z := Nat.le_of_mul_le_mul_right h (Nat.mul_pos pos (scalePos _ _ ok))
  omega

theorem reserve481 (a : Nat → Int) (l : List Nat) (L : Nat) (t : List Step) (e : List Nat)
    (lp : 0<L) (start : ∀ m ∈ l, m ∣ L) (ok : legal L t)
    (dv : ∀ m ∈ e, m ∣ finish L t) (cv : coversZ a (l ++ (labels t ++ e)))
    (lower : 481*L ≤ 5000*missed (fun m => (a m % (m : Int)).toNat) l L)
    (upper : 10^15*totalLoss (fun m => (a m % (m : Int)).toNat) l L t ≤
      87943294453860*(L*scale t)) :
    8256705546140*(L*scale t) ≤ 10^15*reserve L t e := by
  have h := holdBackZ a l L t e lp start ok dv cv
  dsimp only at h
  have b := Nat.mul_le_mul_right (scale t) lower
  rw [Nat.mul_assoc,Nat.mul_assoc 5000] at b
  omega

end EP273.Distortion
