import Support

/-! Exact arithmetic of the last step at cap two. The input counts are
external to the Lean kernel. The Euler product and rounding are internal. -/
namespace EP273.Support
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def ratio : List Nat → Nat × Nat
  | [] => (1,1)
  | p::ps =>
    let (a,b) := ratio ps
    let z := 2*(p-1)
    ((z + if p≤7 then 2 else 3)*a,z*b)

def priorPrimes (q : Nat) :=
  (List.range q).filter fun n => decide (1 < n) && screen n

structure Last where
  q : Nat
  reject : Nat
  saturated : Nat
  extra : Nat
  stripA : Nat
  stripB : Nat
  fermat : Nat
  ceiling : Nat

def terminalData : List Last := [
  ⟨179,16616575140682807,635280661178815,3483839212648,4101620449006,703527529691,2431642126782,197020⟩,
  ⟨181,17550452782420062,510677356451976,3678055623119,4321438366749,747096250365,2559350431661,198190⟩,
  ⟨191,16229213720168151,554866177388025,3785542200297,4356944505081,759057259648,2577761229603,179223⟩,
  ⟨193,16623129398475359,498476238503354,3938923887837,4570922586910,802281101331,2702316202955,184096⟩]

def baseNum (u : Last) : Nat := 3*2^58*(ratio (priorPrimes u.q)).1

def baseDen (u : Last) : Nat := (u.q-1)*(ratio (priorPrimes u.q)).2

def deductions (u : Last) : Nat :=
  3*u.reject+4*(u.stripA+u.stripB+u.fermat)+24*(u.saturated+u.extra)

def checkTerminal (u : Last) : Bool :=
  decide (u.ceiling ≤ 198190) &&
  decide (0 < baseDen u) &&
  decide (10^9 * baseNum u ≤ (10^9*deductions u+3*2^58*u.ceiling)*baseDen u) &&
  decide ((10^9*deductions u+3*2^58*(u.ceiling-1))*baseDen u < 10^9 * baseNum u)

theorem terminalCheck : terminalData.all checkTerminal = true := by decide +kernel

theorem terminalCeiling (u : Last) (h : u ∈ terminalData) :
    10^9 * baseNum u ≤ (10^9*deductions u+3*2^58*198190)*baseDen u := by
  have w := List.all_eq_true.mp terminalCheck u h
  simp only [checkTerminal,Bool.and_eq_true,decide_eq_true_eq] at w
  exact Nat.le_trans w.1.2 (Nat.mul_le_mul_right _
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ w.1.1.1) _))
end EP273.Support
