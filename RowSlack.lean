import ProfilePrices
/-! A missing projection among the three rows on the side of 6
forces an extra twelve units in the first period. -/
namespace EP273.RowProof
set_option autoImplicit false
set_option maxHeartbeats 8000000

def occupied (a : RS) : Prop :=
  ∀ r, r < 6 → r%2 = a 6%2 → r%6 = a 6%6 ∨ r%6 = a 12%6 ∨ r%6 = a 30%6

def hard (a : RS) : Prop :=
  a 6%2 ≠ a 4%2 ∧ a 6%2 ≠ a 10%2 ∧ a 6%2 ≠ a 16%2 ∧
    a 6%2 = a 12%2 ∧ a 6%2 = a 18%2

theorem vacant (a : RS) (key : hard a) (emptyRow : ¬occupied a) (h : Nat) :
    (award (price a)+12)*h ≤ (alive a h).length := by
  have exist : ∃ r, r < 6 ∧ r%2 = a 6%2 ∧ r%6 ≠ a 6%6 ∧ r%6 ≠ a 12%6 ∧
      r%6 ≠ a 30%6 := by
    apply Classical.byContradiction
    intro no
    apply emptyRow
    intro r hr pr
    by_cases x : r%6=a 6%6
    · exact .inl x
    by_cases y : r%6=a 12%6
    · exact .inr (.inl y)
    exact .inr (.inr (Classical.byContradiction (fun z => no ⟨r,hr,pr,x,y,z⟩)))
  obtain ⟨r,hr,pr,x,y,z⟩ := exist
  obtain ⟨A,B,C,D,E⟩ := key
  have law : price a = ⟨248,140,84,60,668,252⟩ := by
    unfold price flag
    rw [decide_eq_false A,decide_eq_false B,decide_eq_false C,decide_eq_true D,decide_eq_true E]
    rfl
  have bump : row a r + 12 ≤ (cell a r).length +
      (price a).p * bit (flag r (a 12) 6) + (price a).q * bit (flag r (a 18) 6) +
      (price a).u * bit (flag r (a 30) 6) + (price a).v * bit (flag r (a 42) 6) := by
    have t := region a hr (decide_eq_false x)
    have aux : ∀ j l : Bool, 668+12 ≤ rect false false false false j false l +
        140*bit j + 60*bit l := by decide
    have v := aux (flag r (a 18) 6) (flag r (a 42) 6)
    simp only [row,law,flag,pr,x,y,z,A,B,C,decide_true,decide_false,
      Bool.false_eq_true,if_false,if_true,rates,bit,Nat.mul_zero,Nat.add_zero] at t v ⊢
    omega
  have hh : award (price a) + 12 ≤ six (fun i => (cell a i).length) := by
    have h0 := budget a 0 (by decide)
    have h1 := budget a 1 (by decide)
    have h2 := budget a 2 (by decide)
    have h3 := budget a 3 (by decide)
    have h4 := budget a 4 (by decide)
    have h5 := budget a 5 (by decide)
    have p := charge (a 12) (price a).p
    have q := charge (a 18) (price a).q
    have u := charge (a 30) (price a).u
    have v := charge (a 42) (price a).v
    have e := countRows a
    have pos : (price a).p+(price a).q+(price a).u+(price a).v ≤
        2*(price a).same+3*(price a).other := by
      rw [law]
      decide
    simp only [six,award] at *
    have : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  apply Nat.le_trans (Nat.mul_le_mul_right h hh)
  rw [← tally]
  have h0 := periodRow a h 0 (by decide)
  have h1 := periodRow a h 1 (by decide)
  have h2 := periodRow a h 2 (by decide)
  have h3 := periodRow a h 3 (by decide)
  have h4 := periodRow a h 4 (by decide)
  have h5 := periodRow a h 5 (by decide)
  simp only [six,Nat.add_mul]
  omega

end EP273.RowProof
