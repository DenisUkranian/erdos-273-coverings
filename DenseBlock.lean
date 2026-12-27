import Std
/-! A deterministic two-coordinate look-ahead criterion.
No enumeration, bounded exponents, sparse support, or restriction
on the number of mixed labels. -/
namespace EP273.DenseBlock
set_option autoImplicit false

theorem unionCount {α : Type} (rows : List α) (f g : α → Bool) :
    (rows.filter (fun i => f i || g i)).length ≤
      (rows.filter f).length + (rows.filter g).length := by
  induction rows with
  | nil => simp
  | cons i rows ih =>
      cases hf : f i <;> cases hg : g i <;>
        simp [List.filter_cons, hf, hg] at * <;> omega

theorem overloadCount {α : Type} (rows : List α) (z : α → Nat) (r y : Nat)
    (hy : 3*y ≤ r) :
    (rows.filter (fun i => decide (r < 3*(y+z i)))).length *
       (r-3*y+1) ≤ 3 * (rows.map z).sum := by
  induction rows with
  | nil => simp
  | cons i rows ih =>
    rw [List.filter_cons, List.map_cons, List.sum_cons]
    by_cases h : r < 3*(y+z i)
    · rw [if_pos (decide_eq_true h), List.length_cons]
      rw [Nat.add_mul, Nat.one_mul]
      have hlocal : r-3*y+1 ≤ 3*z i := by omega
      omega
    · rw [if_neg (by simp [h])]
      omega

/-- Linear joint budget implies multiplicative slack budget. -/
theorem productSlack (q r x y Z : Nat)
    (hq : 3*x ≤ q) (hr : 3*y ≤ r)
    (h : 3*r*x + 3*q*y + 9*Z ≤ q*r) :
    9*Z ≤ (q-3*x)*(r-3*y) := by
  have h1 : q-3*x+3*x=q := Nat.sub_add_cancel hq
  have h2 : r-3*y+3*y=r := Nat.sub_add_cancel hr
  have e : q*r = (q-3*x)*(r-3*y)+3*x*(r-3*y)+(q-3*x)*(3*y)+(3*x)*(3*y) := by
    calc
      q*r = (q-3*x+3*x)*(r-3*y+3*y) := by rw [h1,h2]
      _ = _ := by simp only [Nat.add_mul,Nat.mul_add]; omega
  have ex : 3*r*x = 3*x*(r-3*y)+(3*x)*(3*y) := by
    calc
      3*r*x = 3*x*r := by ac_rfl
      _ = 3*x*(r-3*y+3*y) := by rw [h2]
      _ = _ := by rw [Nat.mul_add]
  have ey : 3*q*y = (q-3*x)*(3*y)+(3*x)*(3*y) := by
    calc
      3*q*y = q*(3*y) := by ac_rfl
      _ = (q-3*x+3*x)*(3*y) := by rw [h1]
      _ = _ := by rw [Nat.add_mul]
  omega

/-- General zero-loss budget for caps 3/2.
Rows marked by f are blocked by first-coordinate labels.
z i bounds additional mixed blocked columns on row i. -/
theorem badRows {α : Type} (rows : List α) (f : α → Bool)
    (z : α → Nat) (q r x y Z : Nat)
    (hrlen : rows.length = q) (hx : (rows.filter f).length ≤ x)
    (hz : (rows.map z).sum ≤ Z)
    (hxq : 3*x ≤ q) (hyr : 3*y ≤ r)
    (hbudget : 3*r*x + 3*q*y + 9*Z ≤ q*r) :
    3*(rows.filter (fun i => f i || decide (r < 3*(y+z i)))).length ≤ q := by
  let b := (rows.filter (fun i => decide (r < 3*(y+z i)))).length
  have hb : b*(r-3*y+1) ≤ 3*Z := Nat.le_trans
    (overloadCount rows z r y hyr) (Nat.mul_le_mul_left _ hz)
  have slack := productSlack q r x y Z hxq hyr hbudget
  have hc : (3*b)*(r-3*y+1) ≤ (q-3*x)*(r-3*y+1) := by
    calc
      (3*b)*(r-3*y+1) = 3*(b*(r-3*y+1)) := by rw [Nat.mul_assoc]
      _ ≤ 3*(3*Z) := Nat.mul_le_mul_left _ hb
      _ = 9*Z := by rw [← Nat.mul_assoc]
      _ ≤ (q-3*x)*(r-3*y) := slack
      _ ≤ (q-3*x)*(r-3*y+1) := Nat.mul_le_mul_left _ (by omega)
  have bc : 3*b ≤ q-3*x := Nat.le_of_mul_le_mul_right hc (by omega)
  have hu := unionCount rows f (fun i => decide (r < 3*(y+z i)))
  have hsum : (rows.filter (fun i => f i || decide (r < 3*(y+z i)))).length ≤ x+b := by
    dsimp [b] at *
    omega
  omega

def good {α : Type} (f : α → Bool) (z : α → Nat) (r y : Nat) (i : α) : Bool :=
    !(f i || decide (r < 3*(y+z i)))

theorem partition {α : Type} (l : List α) (f : α → Bool) :
    (l.filter f).length + (l.filter (fun i => !(f i))).length = l.length := by
  induction l with
  | nil => simp
  | cons i l ih =>
    cases hf : f i <;> simp [List.filter_cons, hf] at * <;> omega

/-- Uniform choice of good rows has amplification at most 3/2.
Each such row has at most one third of its columns blocked. -/
theorem fullBlock {α : Type} (rows : List α) (f : α → Bool)
    (z : α → Nat) (q r x y Z : Nat)
    (hrlen : rows.length = q) (hx : (rows.filter f).length ≤ x)
    (hz : (rows.map z).sum ≤ Z)
    (hxq : 3*x ≤ q) (hyr : 3*y ≤ r)
    (hbudget : 3*r*x + 3*q*y + 9*Z ≤ q*r) :
    2*q ≤ 3*(rows.filter (good f z r y)).length ∧
    ∀ i ∈ rows.filter (good f z r y), f i = false ∧
        3*(y+z i) ≤ r := by
  have hb := badRows rows f z q r x y Z hrlen hx hz hxq hyr hbudget
  have hp := partition rows (fun i => f i || decide (r < 3*(y+z i)))
  constructor
  · unfold good
    omega
  · intro i hi
    have hi' := (List.mem_filter.mp hi).2
    unfold good at hi'
    cases hf : f i <;> simp [hf] at hi'
    exact ⟨rfl, by omega⟩

theorem columnCapacity (r y z s : Nat)
    (hb : 3*(y+z) ≤ r) (hs : r-(y+z) ≤ s) :
    2*r ≤ 3*s := by omega

theorem nonemptyBlock {α : Type} (rows : List α) (f : α → Bool)
    (z : α → Nat) (q r x y Z : Nat)
    (hq : 0<q) (hrlen : rows.length = q)
    (hx : (rows.filter f).length ≤ x) (hz : (rows.map z).sum ≤ Z)
    (hxq : 3*x ≤ q) (hyr : 3*y ≤ r)
    (hbudget : 3*r*x + 3*q*y + 9*Z ≤ q*r) :
    ∃ i ∈ rows, f i = false ∧ 3*(y+z i) ≤ r := by
  obtain ⟨hc, hs⟩ := fullBlock rows f z q r x y Z hrlen hx hz hxq hyr hbudget
  generalize he : rows.filter (good f z r y) = l at hc hs
  cases l with
  | nil => simp at hc; omega
  | cons i l =>
    have hm : i ∈ rows.filter (good f z r y) := by rw [he]; simp
    exact ⟨i, (List.mem_filter.mp hm).1, hs i (by simp)⟩

end EP273.DenseBlock
