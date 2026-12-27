import Gap13
import PairPlan

/-! Consequences of the exclusive density input of the 2,973-row
supplement. The density input itself is external. -/
namespace EP273.Ledger

def afterCells : Q := plus refined (3245028620141,2^55)

theorem afterCellsBounds :
    check full 159093982624 afterCells = true ∧
    check late 40277174246 afterCells = true ∧
    check full 159069982624 (plus afterCells (6755399442,2^48)) = true ∧
    check late 40253174246 (plus afterCells (6755399442,2^48)) = true ∧
    2*8491516426907+3245028620141=20228061473955 := by decide +kernel

end EP273.Ledger
namespace EP273.Rotation
open Distortion
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

def reasons : List Nat := [2,3,2,171,2,5,2,3,2,43,2,119,2,3,2,5,2,227,2,3,2,29,2,
  291,2,3,2,141,2,11,2,3,2,7,2,5,2,3,2,677,2,111,2,3,2,5]

theorem limit2268 (a : RS) (m : Nat) (other : List Nat) (L : Nat)
    (ok : eligible m) (sm : smooth m) (dv : m ∣ L)
    (debit : 432017376*L < 10^12*(exclusive a m other L).length) :
    m ≤ 2268 := by
  have t := oneClass a m other L 432017376 ok dv debit
  have h : m ≤ 2314 := by omega
  apply Nat.le_of_not_gt
  intro big
  have z : ∀ i : Fin 46, witness 0 0 ⟨[],[],0,[]⟩
      (2269+i.val) (reasons[i.val]?.getD 0) = true := by decide +kernel
  have y := z ⟨m-2269,by omega⟩
  dsimp only at y
  rw [show 2269+(m-2269)=m by omega] at y
  exact List.not_mem_nil (witnessOK _ _ _ _ _ y ok
    (fun _ hp g d => (noRough hp g sm d).elim) (by simp) (by simp))

/-- If n divides m*k, the intersection removes at least 1/(m*k).
The result is uniform over the other selected moduli. -/
theorem avoidRatio (a : RS) (m n : Nat) (other : List Nat) (L k : Nat)
    (lm : 0<L) (dm : m ∣ L) (dn : n ∣ L) (mem : n ∈ other)
    (debit : 432017376*L < 10^12*(exclusive a m other L).length)
    (pk : 0<k) (d : n ∣ m*k)
    (size : 10^12*k ≤ 432017376*m*k+10^12) :
    a m%(m.gcd n) ≠ a n%(m.gcd n) := by
  apply exclusion a m n other L 432017376 lm dm dn mem debit
  have pm := Nat.pos_of_dvd_of_pos dm lm
  have bound := Nat.le_of_dvd (Nat.mul_pos pm pk)
    (Nat.lcm_dvd (Nat.dvd_mul_right m k) d)
  by_cases h : 432017376*m ≤ 10^12
  · have le := Nat.mul_le_mul_right m size
    have u := Nat.mul_le_mul_left (10^12-432017376*m) bound
    rw [Nat.sub_mul,Nat.sub_mul] at u
    rw [Nat.add_mul,show 10^12*k*m=10^12*(m*k) by ac_rfl,
      show 432017376*m*k*m=432017376*m*(m*k) by ac_rfl] at le
    omega
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_not_ge h)) (Nat.le_add_right _ _)

theorem avoid2268 (a : RS) (n : Nat) (other : List Nat) (L : Nat)
    (lm : 0<L) (dm : 2268 ∣ L) (dn : n ∣ L) (mem : n ∈ other)
    (debit : 432017376*L < 10^12*(exclusive a 2268 other L).length)
    (small : n ∣ 5040 ∨ n ≤ 49) :
    a 2268%(Nat.gcd 2268 n) ≠ a n%(Nat.gcd 2268 n) := by
  rcases small with d|h
  · exact avoidRatio a 2268 n other L 20 lm dm dn mem debit (by decide)
      (Nat.dvd_trans d (by decide)) (by decide)
  · exact avoidRatio a 2268 n other L n lm dm dn mem debit
      (Nat.pos_of_dvd_of_pos dn lm) (Nat.dvd_mul_left _ _) (by omega)

end EP273.Rotation
