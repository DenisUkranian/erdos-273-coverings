import Gap2016
/-! The four extra deductions are external hypotheses of the numerical model.
The following checks concern their sum and its implications. -/
namespace EP273.Ledger
set_option autoImplicit false

def extraMarked := 169659320407+5999137519+1709645804+25194739341
def afterMarked : Q := plus afterPairs (extraMarked,2^55)

theorem afterMarkedBounds :
    extraMarked=202562843071 ∧
    22028263454415+extraMarked=2*11115413148743 ∧
    check full 159038394734 afterMarked = true ∧
    check late 40221586355 afterMarked = true ∧
    check full 159014394734 (plus afterMarked (6755399442,2^48)) = true ∧
    check late 40197586355 (plus afterMarked (6755399442,2^48)) = true := by
  decide +kernel

end EP273.Ledger

namespace EP273.Rotation
open Distortion
set_option autoImplicit false

theorem avoid2016Marked (a : RS) (n : Nat) (other : List Nat) (L : Nat)
    (lm : 0<L) (dm : 2016 ∣ L) (dn : n ∣ L) (mem : n ∈ other)
    (debit : 487605266*L < 10^12*(exclusive a 2016 other L).length)
    (small : n / Nat.gcd 2016 n ≤ 58) :
    a 2016%(Nat.gcd 2016 n) ≠ a n%(Nat.gcd 2016 n) := by
  apply exclusion a 2016 n other L 487605266 lm dm dn mem debit
  have h : Nat.lcm 2016 n = 2016 * (n / Nat.gcd 2016 n) := by
    have pos := Nat.gcd_pos_of_pos_left n (by decide : 0<2016)
    apply Nat.eq_of_mul_eq_mul_left pos
    rw [Nat.gcd_mul_lcm, Nat.mul_left_comm, Nat.mul_div_cancel' (Nat.gcd_dvd_right 2016 n)]
  rw [h]
  omega

end EP273.Rotation
