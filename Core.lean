import Prices
namespace EP273
set_option maxHeartbeats 3000000
def six (f : Nat → Nat) := f 0 + f 1 + f 2 + f 3 + f 4 + f 5

theorem charge (x t : Nat) :
    six (fun r => t * bit (flag r x 6)) = t := by
  have u : ∀ j : Fin 6, six (fun r => bit (decide (r%6=j.val))) = 1 := by decide +kernel
  have v := u ⟨x%6,by omega⟩
  unfold six at *
  unfold flag
  simp only [← Nat.mul_add]
  rw [v,Nat.mul_one]

theorem countRows (a : RS) :
    six (row a) = 2*(key a).same + 3*(key a).other := by
  have h : ∀ j : Fin 6, ∀ u v : Nat, six (fun r =>
    if decide (r%6=j.val) then 0 else if decide (r%2=j.val%2) then u else v) = 2*u+3*v := by
    intro j u v
    rcases j with ⟨j,hj⟩
    have : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
    rcases this with h|h|h|h|h|h <;> subst j <;> simp [six] <;> omega
  have hh := h ⟨a 6%6,by omega⟩ (key a).same (key a).other
  simp only [Nat.mod_mod_of_dvd (a 6) (show 2 ∣ 6 by decide)] at hh
  exact hh

def quota (a : RS) := target (flag (a 6) (a 4) 2) (flag (a 6) (a 12) 2)
theorem coreQuota (a : RS) : quota a ≤ six (fun r => (cell a r).length) := by
  have h0 := budget a 0 (by decide)
  have h1 := budget a 1 (by decide)
  have h2 := budget a 2 (by decide)
  have h3 := budget a 3 (by decide)
  have h4 := budget a 4 (by decide)
  have h5 := budget a 5 (by decide)
  have p := charge (a 12) (key a).p
  have q := charge (a 18) (key a).q
  have u := charge (a 30) (key a).u
  have v := charge (a 42) (key a).v
  have e := countRows a
  have f : 2 * quota a +(key a).p+(key a).q+(key a).u+(key a).v ≤
      2*(key a).same + 3*(key a).other :=
    payoff (flag (a 6) (a 4) 2) (flag (a 6) (a 10) 2) (flag (a 6) (a 16) 2) (flag (a 6) (a 12) 2)
  simp only [six] at *
  omega
theorem core (a : RS) : 1510 ≤ six (fun r => (cell a r).length) := by
  refine Nat.le_trans ?_ (coreQuota a)
  unfold quota target
  split <;> first | decide | split <;> decide
end EP273
