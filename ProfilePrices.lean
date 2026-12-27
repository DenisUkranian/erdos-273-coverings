import Profiles

/-! A dual certificate on the six residue rows. Both the 12-class
and the 18-class can pay their penalty on only one side. -/
namespace EP273.RowProof
set_option maxHeartbeats 16000000
set_option autoImplicit false

def rates : Bool → Bool → Bool → Bool → Bool → Law
  | false, false, false, false, false => ⟨252,84,144,96,816,252⟩
  | false, false, false, false, true => ⟨252,208,112,80,768,252⟩
  | false, false, false, true, false => ⟨336,84,84,96,756,252⟩
  | false, false, false, true, true => ⟨248,140,84,60,668,252⟩
  | false, false, true, false, false => ⟨336,112,126,84,714,336⟩
  | false, false, true, false, true => ⟨336,182,98,70,672,336⟩
  | false, false, true, true, false => ⟨357,112,84,84,672,336⟩
  | false, false, true, true, true => ⟨258,105,84,48,573,336⟩
  | false, true, false, false, false => ⟨315,105,144,72,648,315⟩
  | false, true, false, false, true => ⟨315,160,112,64,608,315⟩
  | false, true, false, true, false => ⟨252,105,84,72,588,315⟩
  | false, true, false, true, true => ⟨196,112,84,48,532,315⟩
  | false, true, true, false, false => ⟨420,140,126,63,567,420⟩
  | false, true, true, false, true => ⟨420,144,98,60,536,420⟩
  | false, true, true, true, false => ⟨273,140,84,63,525,420⟩
  | false, true, true, true, true => ⟨210,84,84,60,462,420⟩
  | true, false, false, false, false => ⟨284,144,98,60,420,536⟩
  | true, false, false, false, true => ⟨315,140,126,63,420,567⟩
  | true, false, false, true, false => ⟨420,175,126,63,420,567⟩
  | true, false, false, true, true => ⟨280,0,147,84,280,588⟩
  | true, false, true, false, false => ⟨272,160,112,64,315,608⟩
  | true, false, true, false, true => ⟨312,105,144,72,315,648⟩
  | true, false, true, true, false => ⟨315,200,144,72,315,648⟩
  | true, false, true, true, true => ⟨315,105,168,96,315,672⟩
  | true, true, false, false, false => ⟨357,182,98,70,336,672⟩
  | true, true, false, false, true => ⟨399,112,126,84,336,714⟩
  | true, true, false, true, false => ⟨336,224,126,84,336,714⟩
  | true, true, false, true, true => ⟨224,0,147,105,224,735⟩
  | true, true, true, false, false => ⟨348,208,112,80,252,768⟩
  | true, true, true, false, true => ⟨396,84,144,96,252,816⟩
  | true, true, true, true, false => ⟨252,256,144,96,252,816⟩
  | true, true, true, true, true => ⟨168,0,168,120,168,840⟩

theorem dual : ∀ a b c d e s i j k l : Bool,
    (i = true → s = d) → (j = true → s = e) →
    let w := rates a b c d e
    (if s then w.same else w.other) ≤
    rect (s == a) (s == b) (s == c) i j k l +
      w.p * bit i + w.q * bit j + w.u * bit k + w.v * bit l := by decide +kernel

def award (w : Law) : Nat := (2*w.same + 3*w.other) - (w.p+w.q+w.u+w.v)
def price (a : RS) := rates (flag (a 6) (a 4) 2) (flag (a 6) (a 10) 2)
  (flag (a 6) (a 16) 2) (flag (a 6) (a 12) 2) (flag (a 6) (a 18) 2)

def row (a : RS) (r : Nat) :=
  if flag r (a 6) 6 then 0 else
  if flag r (a 6) 2 then (price a).same else (price a).other

theorem budget (a : RS) (r : Nat) (hr : r<6) :
    row a r ≤ (cell a r).length +
      (price a).p * bit (flag r (a 12) 6) + (price a).q * bit (flag r (a 18) 6) +
      (price a).u * bit (flag r (a 30) 6) + (price a).v * bit (flag r (a 42) 6) := by
  unfold row
  cases h : flag r (a 6) 6 with
  | true => simp
  | false =>
    have imp (m : Nat) : flag r (a m) 6 = true → flag r (a 6) 2 = flag (a 6) (a m) 2 := by
      simp only [flag,decide_eq_true_eq]
      intro e
      have q := congrArg (· % 2) e
      simp only [Nat.mod_mod_of_dvd _ (show 2 ∣ 6 by decide)] at q
      simp only [q, eq_comm]
    have t := dual (flag (a 6) (a 4) 2) (flag (a 6) (a 10) 2) (flag (a 6) (a 16) 2) (flag (a 6) (a 12) 2)
      (flag (a 6) (a 18) 2)      (flag r (a 6) 2) (flag r (a 12) 6) (flag r (a 18) 6) (flag r (a 30) 6) (flag r (a 42) 6) (imp 12) (imp 18)
    simp only [eqbit] at t
    have h1 := region a hr h
    simp only [Bool.false_eq_true, if_false]
    unfold price
    omega
theorem countRows (a : RS) :
    six (row a) = 2*(price a).same + 3*(price a).other := by
  have h : ∀ j : Fin 6, ∀ u v : Nat, six (fun r =>
    if decide (r%6=j.val) then 0 else if decide (r%2=j.val%2) then u else v) = 2*u+3*v := by
    intro j u v
    rcases j with ⟨j,hj⟩
    have : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
    rcases this with h|h|h|h|h|h <;> subst j <;> simp [six] <;> omega
  have hh := h ⟨a 6%6,by omega⟩ (price a).same (price a).other
  simp only [Nat.mod_mod_of_dvd (a 6) (show 2 ∣ 6 by decide)] at hh
  exact hh

theorem headCount (a : RS) : award (price a) ≤ six (fun r => (cell a r).length) := by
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
  simp only [six,award] at *
  omega

theorem periodCount (a : RS) (h : Nat) : award (price a)*h ≤ (alive a h).length := by
  apply Nat.le_trans (Nat.mul_le_mul_right h (headCount a))
  rw [← tally]
  have h0 := periodRow a h 0 (by decide)
  have h1 := periodRow a h 1 (by decide)
  have h2 := periodRow a h 2 (by decide)
  have h3 := periodRow a h 3 (by decide)
  have h4 := periodRow a h 4 (by decide)
  have h5 := periodRow a h 5 (by decide)
  simp only [six,Nat.add_mul]
  omega


theorem outerScore (a : RS) (h : Profiles.profile a ∈ Profiles.outer) :
    1962 ≤ award (price a) := by
  have e : ∀ A B C D E : Bool,
      Profiles.code A (B == A) (D == A) (C == A) (E == A) ∈ Profiles.outer →
      1962 ≤ award (rates A B C D E) := by decide +kernel
  apply e
  have flip (x y : Nat) : flag x y 2 = flag y x 2 := by simp [flag,eq_comm]
  have k (m : Nat) : (flag (a 6) (a m) 2 == flag (a 6) (a 4) 2) = flag (a m) (a 4) 2 := by
    rw [flip (a 6) (a m),eqbit]
  simpa only [k] using h

theorem topScore (a : RS) (h : Profiles.profile a = 111111) : 2400 ≤ award (price a) := by
  have e : ∀ A B C D E : Bool,
      Profiles.code A (B == A) (D == A) (C == A) (E == A) = 111111 →
      2400 ≤ award (rates A B C D E) := by decide +kernel
  apply e
  have flip (x y : Nat) : flag x y 2 = flag y x 2 := by simp [flag,eq_comm]
  have k (m : Nat) : (flag (a 6) (a m) 2 == flag (a 6) (a 4) 2) = flag (a m) (a 4) 2 := by
    rw [flip (a 6) (a m),eqbit]
  simpa only [k] using h

end EP273.RowProof
