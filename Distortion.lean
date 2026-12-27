import Integers

/-! Exact capped redistribution on successive refinements of a period.
All masses are integral after multiplication by an explicit common factor. -/
namespace EP273.Distortion
set_option maxHeartbeats 3000000

structure Step where
  q : Nat
  num : Nat
  den : Nat
  mods : List Nat

def common : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * common n

theorem commonPos (n : Nat) : 0 < common n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos _) ih

theorem commonDiv {s q : Nat} (hp : 0<s) (h : s≤q) : s ∣ common q := by
  induction q with
  | zero => omega
  | succ q ih =>
    rw [common]
    by_cases e : s=q+1
    · exact e ▸ Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_left _ _)

def Step.factor (u : Step) := u.den * u.q * common u.q

/-- The mass inherited by each of s live children per unit of parent mass. -/
def Step.share (u : Step) (s : Nat) :=
  min (u.num * common u.q) (u.factor / s)

def Step.cost (u : Step) (s : Nat) :=
  (u.den * u.q - u.num * s) * common u.q

theorem conserved (u : Step) (s : Nat) (h : s ≤ u.q) :
    u.cost s + s * u.share s = u.factor := by
  by_cases z : s=0
  · simp [z,Step.cost,Step.factor]
  have dv : s ∣ u.factor :=
    Nat.dvd_trans (commonDiv (by omega) h) (Nat.dvd_mul_left _ _)
  have div := Nat.mul_div_cancel' dv
  unfold Step.share
  by_cases g : u.num*common u.q ≤ u.factor/s
  · rw [Nat.min_eq_left g]
    have r := Nat.mul_le_mul_left s g
    rw [div] at r
    unfold Step.cost Step.factor at *
    rw [Nat.sub_mul, Nat.mul_left_comm s u.num, ← Nat.mul_assoc] at *
    omega
  · rw [Nat.min_eq_right (by omega),div]
    have r := Nat.mul_le_mul_left s (Nat.le_of_not_ge g)
    rw [div] at r
    unfold Step.cost Step.factor at *
    rw [Nat.mul_left_comm s u.num, ← Nat.mul_assoc] at r
    rw [Nat.sub_mul,Nat.sub_eq_zero_of_le r,Nat.zero_add]

def children (a : RS) (x L : Nat) (u : Step) :=
  (List.range u.q).filter (fun j => away a u.mods (x+L*j))

def scale : List Step → Nat
  | [] => 1
  | u::t => u.factor * scale t

def labels : List Step → List Nat
  | [] => []
  | u::t => u.mods ++ labels t

def legal : Nat → List Step → Prop
  | _, [] => True
  | L, u::t => 0 < u.q ∧ 0 < u.den ∧ u.den ≤ u.num ∧
      (∀ m ∈ u.mods, m ∣ L*u.q) ∧ legal (L*u.q) t

def loss (a : RS) (x L : Nat) : List Step → Nat
  | [] => 0
  | u::t =>
    let s := children a x L u
    u.cost s.length * scale t +
      u.share s.length * wt s (fun j => loss a (x+L*j) (L*u.q) t)

theorem sumConstant {s : List Nat} (f : Nat → Nat) (v : Nat)
    (e : ∀ j ∈ s, f j=v) : wt s f = s.length*v := by
  induction s with
  | nil => simp [wt]
  | cons i t ih =>
    rw [wt,e i (by simp),ih (fun j h => e j (by simp [h])),List.length_cons,Nat.succ_mul,
      Nat.add_comm]

theorem stay {x d m : Nat} (h : m ∣ d) (j : Nat) : (x+d*j)%m=x%m := by
  obtain ⟨b,rfl⟩ := h
  rw [Nat.mul_assoc,Nat.add_mul_mod_self_left]

/-- Covering a whole arithmetic progression consumes all of its initial mass. -/
theorem fullLoss (a : RS) (x L : Nat) (t : List Step) (ok : legal L t)
    (cv : ∀ i : Nat, ∃ m ∈ labels t, (x+L*i)%m = a m%m) : loss a x L t=scale t := by
  induction t generalizing x L with
  | nil => simpa [labels] using cv 0
  | cons u t ih =>
    obtain ⟨_,_,_,dv,tail⟩ := ok
    let s := children a x L u
    have len : s.length ≤ u.q := by
      have h : s.Sublist (List.range u.q) := List.filter_sublist
      simpa using h.length_le
    have recStep : ∀ j ∈ s, loss a (x+L*j) (L*u.q) t=scale t := by
      intro j hj
      apply ih _ _ tail
      intro i
      obtain ⟨m,hm,g⟩ := cv (j+u.q*i)
      rw [Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc] at g
      rcases List.mem_append.mp hm with h|h
      · rw [stay (dv m h)] at g
        exact ((of_decide_eq_true (List.all_eq_true.mp (List.mem_filter.mp hj).2 m h)) g).elim
      · exact ⟨m,h,g⟩
    change u.cost s.length * scale t +
      u.share s.length * wt s (fun j => loss a (x+L*j) (L*u.q) t) = u.factor * scale t
    rw [sumConstant _ (scale t) recStep, ← Nat.mul_assoc,Nat.mul_comm (u.share _),
      ← Nat.add_mul,conserved u _ len]

def roots (a : RS) (l : List Nat) (L : Nat) := (List.range L).filter (away a l)

/-- No hypothesis on the number of stages, their prime factors or their exponents. -/
theorem coverLoss (a : RS) (l : List Nat) (L : Nat) (t : List Step)
    (dv : ∀ m ∈ l, m ∣ L) (ok : legal L t) (cv : covers a (l ++ labels t)) :
    wt (roots a l L) (fun x => loss a x L t) = missed a l L * scale t := by
  apply sumConstant
  intro x hx
  apply fullLoss _ _ _ _ ok
  intro i
  obtain ⟨m,hm,h⟩ := cv (x+L*i)
  rcases List.mem_append.mp hm with g|g
  · rw [stay (dv m g)] at h
    exact ((of_decide_eq_true (List.all_eq_true.mp (List.mem_filter.mp hx).2 m g)) h).elim
  · exact ⟨m,g,h⟩

theorem scalePos (L : Nat) (t : List Step) (ok : legal L t) : 0 < scale t := by
  induction t generalizing L with
  | nil => exact Nat.zero_lt_one
  | cons u t ih =>
    obtain ⟨p,d,_,_,g⟩ := ok
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos d p) (commonPos u.q)) (ih _ g)

theorem necessaryLossZ (a : Nat → Int) (l : List Nat) (b : Nat) (hb : 0<b)
    (nd : l.Nodup) (eligibleHead : ∀ m ∈ l, eligible m ∧ smooth m)
    (dv : ∀ m ∈ l, m ∣ size b) (t : List Step) (ok : legal (size b) t)
    (cv : coversZ a (l ++ labels t)) :
    let w := fun m => (a m % (m : Int)).toNat
    size b * scale t < 50 * wt (roots w l (size b)) (fun x => loss w x (size b) t) := by
  dsimp only
  rw [coverLoss _ _ _ _ dv ok (restrictNat a _ cv),← Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right (seven l _ nd eligibleHead b hb dv) (scalePos _ _ ok)
end EP273.Distortion
