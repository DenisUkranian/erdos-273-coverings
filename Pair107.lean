import Refund
import Sift
/-! Arithmetic for two different inputs to the tail calculation.
The paired divisor inequality and rounding refinement below do not
depend on either numerical ledger. -/
namespace EP273.Ledger
set_option autoImplicit false

/-- For a unit modulo 3, one of the two successors is a multiple of 3. -/
theorem pairedSuccessors (a : Nat) (large : 2 < a) (unit : a % 3 ≠ 0) :
    ¬ (prime (a+1) ∧ prime (2*a+1)) := by
  intro h
  by_cases b : (a+1)%3 = 0
  · have := h.1.2 3 (by decide) (Nat.dvd_of_mod_eq_zero b)
    omega
  · have e : a%3=1 := by omega
    have u : (2*a+1)%3=0 := by rw [Nat.add_mod,Nat.mul_mod,e]
    have := h.2.2 3 (by decide) (Nat.dvd_of_mod_eq_zero u)
    omega

theorem pairSaving (m f k y : Nat) (bound : k+f ≤ m) :
    f + min (m-f) y + (k-y) ≤ m := by omega

/-- Refining a floor by any positive integer factor leaves
the previously rounded mass intact. -/
theorem refineFloor (n d r : Nat) (pos : 0<d) (factor : 0<r) :
    r*(n/d) ≤ (r*n)/d ∧ (r*n)/d < r*(n/d) + r := by
  constructor
  · apply (Nat.le_div_iff_mul_le pos).2
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self n d)
  · apply (Nat.div_lt_iff_lt_mul pos).2
    rw [← Nat.mul_succ, Nat.mul_assoc]
    apply Nat.mul_lt_mul_of_pos_left _ factor
    rw [Nat.succ_mul]
    have := Nat.mod_add_div n d
    have := Nat.mod_lt n pos
    rw [Nat.mul_comm (n/d)]
    omega

def arcSaving : Q := (204600429491 + 66635297483 - 4729150548, 2^55)

def arcFull : Q := (7710759931089218817467281090301542618410044198828568481227803753,
  47974593096556432956754287477582131032854385131520000000000000000)
def arcLate : Q := (7971772806825365504115812030832000675715083888288955749,
  190215807457143304610357863539914763631833271530747330560)

def roundAfter (x c : Q) (n : Nat) : Bool :=
  let b := plus c (n,10^12)
  let a := plus c (n-1,10^12)
  x.2 > 0 && a.2 > 0 && b.2 > 0 &&
    a.1*x.2 < x.1*a.2 && x.1*b.2 < b.1*x.2

theorem arcBounds :
    same arcSaving (133253288213,2^54) = true ∧
    roundAfter arcFull arcSaving 160718508762 = true ∧
    roundAfter arcLate arcSaving 41901700384 = true ∧
    roundAfter arcFull (plus arcSaving (6755399442,2^48)) 160694508762 = true ∧
    roundAfter arcLate (plus arcSaving (6755399442,2^48)) 41877700384 = true := by
  decide +kernel

/-- Separate comparison, requiring that the same saving can be transferred
to the newer ledger without overlap. -/
theorem combinedBounds :
    check full 159517646463 (plus merged arcSaving) = true ∧
    check late 40700838085 (plus merged arcSaving) = true ∧
    check full 159493646463 (plus (plus merged arcSaving) (6755399442,2^48)) = true ∧
    check late 40676838085 (plus (plus merged arcSaving) (6755399442,2^48)) = true := by
  decide +kernel

end EP273.Ledger
