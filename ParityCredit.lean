import MaskCredit

/-! All admissible moduli choose one parity. Once the two sides have
been aligned separately, losses at a valuation bucket can be combined.
The proportional version keeps the choice fixed across buckets. -/
namespace EP273.Distortion.Alignment
set_option autoImplicit false

theorem parityAtom (x y z t a b missing n low : Nat)
    (load : x+y ≤ z) (even : a+missing ≤ n) (odd : b+missing ≤ n)
    (base : low ≤ z-t) :
    a*(x-t)+b*(y-t)+missing*low ≤ n*(z-t) := by
  have e := Nat.mul_le_mul_right (x-t) even
  have o := Nat.mul_le_mul_right (y-t) odd
  rw [Nat.add_mul] at e o
  have h : x-t+(y-t) ≤ z-t := by omega
  have u := Nat.mul_le_mul_left (n-missing) h
  rw [Nat.mul_add, Nat.sub_mul, Nat.sub_mul, Nat.sub_mul] at u
  have g₁ := Nat.mul_le_mul_right (x-t) (show missing ≤ n by omega)
  have g₂ := Nat.mul_le_mul_right (y-t) (show missing ≤ n by omega)
  have g₃ := Nat.mul_le_mul_right (z-t) (show missing ≤ n by omega)
  have g₄ := Nat.mul_le_mul_left missing base
  omega

theorem slope (x z t : Nat) (h : x ≤ z) : z*(x-t) ≤ x*(z-t) := by
  rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm z x]
  have := Nat.mul_le_mul_right t h
  omega

theorem oneSide (x z t a missing n : Nat)
    (h : x ≤ z) (room : a+missing ≤ n) :
    z*(a*(x-t)) + missing*(x*(z-t)) ≤ n*(x*(z-t)) := by
  have e := Nat.mul_le_mul_left a (slope x z t h)
  have u := Nat.mul_le_mul_right (x*(z-t)) room
  rw [Nat.add_mul] at u
  rw [Nat.mul_left_comm]
  exact Nat.le_trans (Nat.add_le_add_right e _) u

theorem proportional (x y z t a b p q n : Nat)
    (load : x+y ≤ z) (even : a+p ≤ n) (odd : b+q ≤ n) :
    z*(a*(x-t)+b*(y-t)) + (p*x+q*y)*(z-t) ≤ n*(z*(z-t)) := by
  have e := oneSide x z t a p n (by omega) even
  have o := oneSide y z t b q n (by omega) odd
  have h := Nat.mul_le_mul_left n (Nat.mul_le_mul_right (z-t) load)
  rw [Nat.add_mul, Nat.mul_add] at h
  rw [Nat.mul_add, Nat.add_mul, Nat.mul_assoc p, Nat.mul_assoc q]
  omega

end EP273.Distortion.Alignment
