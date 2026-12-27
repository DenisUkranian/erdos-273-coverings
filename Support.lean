import Tail

/-!
The following implication uses external mass and price hypotheses.
It is independent of the unconditional 7-smooth obstruction.
-/
namespace EP273.Support

def bonus (q : Nat) : Nat :=
  match q with
  | 107 => 177420
  | 109 => 144205
  | 113 => 147410
  | 127 => 38156
  | 131 => 55126
  | 137 => 9634
  | _ => 0

def cap (q : Nat) := if 173 < q then 255000 else 340000 + bonus q
def late (q : Nat) := if 173 < q then 1 else 0
def small := [107,109,113,127,131,137,139]
def discount (q : Nat) := 149-q

theorem wtBound (l : List Nat) (nd : l.Nodup) (f : Nat → Nat)
    (supp : ∀ q ∈ l, q ∉ small → f q = 0) : wt l f ≤ wt small f := by
  have step (s : List Nat) (h : ∀ q ∈ s, q ∉ small → f q = 0) :
      wt s f = wt (s.filter small.contains) f := by
    induction s with
    | nil => rfl
    | cons q t ih =>
      have e := ih (fun i hi => h i (by simp [hi]))
      by_cases y : q ∈ small
      · simp [List.filter_cons,wt,y,e]
      · simp [List.filter_cons,wt,y,e,h q (by simp) y]
  rw [step l supp]
  apply wtSub _ _ _ (nd.sublist List.filter_sublist)
  intro m hm
  simpa using (List.mem_filter.mp hm).2

theorem countLate (l : List Nat) (e : ∃ q ∈ l, 173 < q) : 0 < wt l late := by
  obtain ⟨q,hq,h⟩ := e
  have a := wtSub late [q] l (by simp) (by simpa)
  simpa [wt,late,h] using a

theorem nine (l : List Nat) (nd : l.Nodup) (e : ∃ q ∈ l, 173 < q)
    (mass : 3223191 < wt l cap) : 9 ≤ l.length := by
  have hb := wtBound l nd bonus (by
    intro q _ h
    simp [small] at h
    unfold bonus
    split <;> simp_all)
  have x : wt small bonus = 571951 := by decide +kernel
  have y (s : List Nat) : wt s cap + 85000 * wt s late ≤ 340000*s.length + wt s bonus := by
    induction s with
    | nil => simp [wt]
    | cons q s ih =>
      simp only [wt,List.length_cons]
      by_cases h : 173 < q <;> simp [cap,late,h] <;> omega
  have := y l
  have := countLate l e
  omega

def screen (n : Nat) := (List.range n).all fun d => decide (d ≤ 1 ∨ n%d ≠ 0)

/-- Only used for the two finite lists below 179. -/
def screen179 (n : Nat) := (List.range (min 14 n)).all fun d => decide (d ≤ 1 ∨ n%d ≠ 0)

theorem short (q : Nat) (p : prime q) (h : 103 < q) :
    (q < 149 → q ∈ small) ∧ (173 < q → 179 ≤ q) := by
  by_cases z : q < 179
  · have k : screen179 q = true := by
      apply List.all_eq_true.mpr
      intro d hd
      have := Nat.lt_of_lt_of_le (List.mem_range.mp hd) (Nat.min_le_right 14 q)
      apply decide_eq_true
      by_cases g : 1 < d
      · right
        intro eq
        exact (Nat.ne_of_lt this) (p.2 d g (Nat.dvd_of_mod_eq_zero eq))
      · exact .inl (by omega)
    have f : ∀ n : Fin 179, 103 < n.val → screen179 n.val = true →
         (n.val < 149 → n.val ∈ small) ∧ (173 < n.val → 179 ≤ n.val) := by decide +kernel
    exact f ⟨q,z⟩ h k
  · omega

/-- Consequence for a list of distinct primes with the stated loss budget. -/
theorem slots (l : List Nat) (nd : l.Nodup) (e : ∃ q ∈ l, 173 < q)
    (mass : 3223191 < wt l cap) (ok : ∀ q ∈ l, prime q ∧ 103 < q) :
    1182 ≤ wt l (fun q => q-1) := by
  have b (q : Nat) (h : q ∈ l) := short q (ok q h).1 (ok q h).2
  have hb := wtBound l nd discount (by
    intro q h r
    have : ¬ q < 149 := fun g => r ((b q h).1 g)
    unfold discount
    omega)
  have hd : wt small discount = 180 := by decide +kernel
  have y (s : List Nat) (hh : ∀ q ∈ s, q ∈ l) :
      148*s.length + 30*wt s late ≤ wt s (fun q => q-1) + wt s discount := by
    induction s with
    | nil => simp [wt]
    | cons q s ih =>
      have hs := ih (fun x h => hh x (by simp [h]))
      have hq := (b q (hh q (by simp))).2
      simp only [wt,List.length_cons]
      by_cases h : 173 < q <;> simp [late,h,discount] <;> omega
  have := y l (fun _ h => h)
  have := countLate l e
  have := nine l nd e mass
  omega
end EP273.Support

namespace EP273.Support

def den103 := 10898711098236600320000000000000000
def num103 := 1294950068133602886722603727026323
def den173 := 3778811969918623289129576693760000000000000000
def num173 := 466229205722584649886590418608704377496695139

/-- Clear the denominators before rounding. -/
theorem thresholds :
    num103*1000000000 + 3223191*den103 < 122040000*den103 ∧
    num173*1000000000 + 220160*den173 < 123600000*den173 := by decide +kernel

/-- If the proposed ceiling bounds the loss of a covering, its rounded
cost must exceed the residual lower bound. -/
theorem residual (ps : List Nat)
    (h : 122040000*den103 ≤ num103*1000000000 + wt ps cap*den103) :
    3223191 < wt ps cap := by
  apply Nat.lt_of_not_ge
  intro bad
  have b := Nat.add_le_add_left (Nat.mul_le_mul_right den103 bad) (num103*1000000000)
  exact (Nat.not_le_of_gt thresholds.1) (Nat.le_trans h b)
end EP273.Support
