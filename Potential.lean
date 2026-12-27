import Budget
/-! The unbounded remainder of the gap calculation, with all denominators cleared.
The tail cap is 4/3. Each entry records an upper charge and the next Euler weight. -/
namespace EP273.Gap
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem polynomial (x : Nat) (h : 616 ≤ x) :
    20*x*(x+5)*4 + 27*x*(3*x*x+12*x+8) ≤ 27*(x+5)*(3*x*x) := by
  have b := Nat.mul_le_mul_left x h
  have z : 80*(x*x)+400*x+(81*(x*x*x)+324*(x*x)+216*x) ≤
      81*(x*x*x)+405*(x*x) := by omega
  simp only [Nat.mul_add,Nat.add_mul]
  apply Nat.le_trans _ (Nat.le_trans z _)
  · exact Nat.le_of_eq (by
      change 20*x*x*4+20*x*5*4+(27*x*(3*x*x)+27*x*(12*x)+27*x*8) =
        (20*4)*(x*x)+(20*5*4)*x+((27*3)*(x*x*x)+(27*12)*(x*x)+(27*8)*x)
      ac_rfl)
  · exact Nat.le_of_eq (by
      change (27*3)*(x*x*x)+(27*5*3)*(x*x) = 27*x*(3*x*x)+27*5*(3*x*x)
      ac_rfl)

theorem drop (x w v a : Nat) (h : 616 ≤ x)
    (price : 3*x*x*a ≤ 4*w) (step : 3*x*x*v ≤ (3*x*x+12*x+8)*w) :
    20*x*(x+5)*a + 27*x*v ≤ 27*(x+5)*w := by
  have r := Nat.add_le_add (Nat.mul_le_mul_left (20*x*(x+5)) price)
    (Nat.mul_le_mul_left (27*x) step)
  have z := Nat.mul_le_mul_right w (polynomial x h)
  apply Nat.le_of_mul_le_mul_left _ (show 0<3*x*x from
    Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega))
  rw [Nat.mul_add]
  rw [Nat.add_mul] at z
  apply Nat.le_trans _ (Nat.le_trans r (Nat.le_trans _ (Nat.le_trans z _)))
  · exact Nat.le_of_eq (by ac_rfl)
  · exact Nat.le_of_eq (by ac_rfl)
  · exact Nat.le_of_eq (by ac_rfl)

structure Entry where
  fee : Nat
  next : Nat

def admissible (x w : Nat) : List Entry → Prop
  | [] => True
  | e::s => 3*x*x*e.fee ≤ 4*w ∧ 3*x*x*e.next ≤ (3*x*x+12*x+8)*w ∧
    admissible (x+5) e.next s

def bill : List Entry → Nat
  | [] => 0
  | e::s => e.fee + bill s

/-- One bound independent of the length of the remaining list. -/
theorem telescope (x w : Nat) (s : List Entry) (hx : 616≤x) (ok : admissible x w s) :
    20*x*bill s ≤ 27*w := by
  induction s generalizing x w with
  | nil => simp [bill]
  | cons e s ih =>
    obtain ⟨a,b,c⟩ := ok
    have h := drop x w e.next e.fee hx a b
    have z := Nat.mul_le_mul_left x (ih _ _ (by omega) c)
    apply Nat.le_of_mul_le_mul_left _ (show 0<x+5 by omega)
    rw [bill,Nat.mul_add,Nat.mul_add]
    apply Nat.le_trans _ (Nat.le_trans h _)
    · apply Nat.add_le_add
      · exact Nat.le_of_eq (by ac_rfl)
      · exact Nat.le_trans (Nat.le_of_eq (by ac_rfl))
          (Nat.le_trans z (Nat.le_of_eq (by ac_rfl)))
    · exact Nat.le_of_eq (by ac_rfl)

theorem tail (w : Nat) (s : List Entry) (ok : admissible (20000000-30030) w s) :
    20*(20000000-30030)*bill s ≤ 27*w := telescope _ w s (by decide) ok

end EP273.Gap
