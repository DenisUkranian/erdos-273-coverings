import Gap2268
/-! Exclusive mass after retaining twelve members of E.
The tree comparison and tail inputs are external. -/
namespace EP273.Ledger

def afterPairs : Q := plus afterCells (1587349314411+212852666049,2^55)

theorem afterPairsBounds :
    check full 159044016982 afterPairs = true ∧
    check late 40227208604 afterPairs = true ∧
    check full 159020016982 (plus afterPairs (6755399442,2^48)) = true ∧
    check late 40203208604 (plus afterPairs (6755399442,2^48)) = true ∧
    20228061473955+1587349314411+212852666049=22028263454415 := by decide +kernel

end EP273.Ledger

namespace EP273.Rotation
open Distortion
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

def reasons2016 : List Nat := [2,3,2,43,2,7,2,3,2,1113,2,113,2,3,2,19,2,5,2,3,2,1119,2,13,2,3,2,5,2,23,2,3,2,7,2,119,2,3,2,11,2,29,2,3,2,1131,2,5,2,3,2,147,2,19,2,3,2,5]

theorem limit2016 (a : RS) (m : Nat) (other : List Nat) (L : Nat)
    (ok : eligible m) (sm : smooth m) (dv : m ∣ L)
    (debit : 481983018*L < 10^12*(exclusive a m other L).length) :
    m ≤ 2016 := by
  have t := oneClass a m other L 481983018 ok dv debit
  have h : m ≤ 2074 := by omega
  apply Nat.le_of_not_gt
  intro big
  have z : ∀ i : Fin 58, witness 0 0 ⟨[],[],0,[]⟩
      (2017+i.val) (reasons2016[i.val]?.getD 0) = true := by decide +kernel
  have y := z ⟨m-2017,by omega⟩
  dsimp only at y
  rw [show 2017+(m-2017)=m by omega] at y
  exact List.not_mem_nil (witnessOK _ _ _ _ _ y ok
    (fun _ hp g d => (noRough hp g sm d).elim) (by simp) (by simp))

/-- If n divides m*k, the intersection removes at least 1/(m*k).
The result is uniform over the other selected moduli. -/
theorem avoidAtNewPrice (a : RS) (m n : Nat) (other : List Nat) (L k : Nat)
    (lm : 0<L) (dm : m ∣ L) (dn : n ∣ L) (mem : n ∈ other)
    (debit : 481983018*L < 10^12*(exclusive a m other L).length)
    (pk : 0<k) (d : n ∣ m*k)
    (size : 10^12*k ≤ 481983018*m*k+10^12) :
    a m%(m.gcd n) ≠ a n%(m.gcd n) := by
  apply exclusion a m n other L 481983018 lm dm dn mem debit
  have pm := Nat.pos_of_dvd_of_pos dm lm
  have bound := Nat.le_of_dvd (Nat.mul_pos pm pk)
    (Nat.lcm_dvd (Nat.dvd_mul_right m k) d)
  by_cases h : 481983018*m ≤ 10^12
  · have le := Nat.mul_le_mul_right m size
    have u := Nat.mul_le_mul_left (10^12-481983018*m) bound
    rw [Nat.sub_mul,Nat.sub_mul] at u
    rw [Nat.add_mul,show 10^12*k*m=10^12*(m*k) by ac_rfl,
      show 481983018*m*k*m=481983018*m*(m*k) by ac_rfl] at le
    omega
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_not_ge h)) (Nat.le_add_right _ _)

theorem avoid2016 (a : RS) (n : Nat) (other : List Nat) (L : Nat)
    (lm : 0<L) (dm : 2016 ∣ L) (dn : n ∣ L) (mem : n ∈ other)
    (debit : 481983018*L < 10^12*(exclusive a 2016 other L).length)
    (small : n ∣ 5040 ∨ n ≤ 35) :
    a 2016%(Nat.gcd 2016 n) ≠ a n%(Nat.gcd 2016 n) := by
  rcases small with d|h
  · exact avoidAtNewPrice a 2016 n other L 5 lm dm dn mem debit (by decide)
      (Nat.dvd_trans d (by decide)) (by decide)
  · exact avoidAtNewPrice a 2016 n other L n lm dm dn mem debit
      (Nat.pos_of_dvd_of_pos dn lm) (Nat.dvd_mul_left _ _) (by omega)

end EP273.Rotation
