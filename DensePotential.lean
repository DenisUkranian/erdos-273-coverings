import Std
/-! A general budget propagation lemma for arbitrarily dense interactions.
All numerical quantities are integer-scaled; no finite enumeration of
congruence classes is used. -/
namespace EP273.DensePotential
set_option autoImplicit false

theorem countUnion {α : Type} (rows : List α) (f g : α → Bool) :
    (rows.filter (fun i => f i || g i)).length ≤
      (rows.filter f).length + (rows.filter g).length := by
  induction rows with
  | nil => simp
  | cons i rows ih =>
    cases hf : f i <;> cases hg : g i <;>
      simp [List.filter_cons,hf,hg] at * <;> omega

theorem countOverflow {α : Type} (rows : List α) (b : α → Nat) (A D : Nat)
    (ha : A ≤ D) :
    (rows.filter (fun i => decide (D<A+b i))).length *
      (D-A+1) ≤ (rows.map b).sum := by
  induction rows with
  | nil => simp
  | cons i rows ih =>
    rw [List.filter_cons,List.map_cons,List.sum_cons]
    by_cases h : D<A+b i
    · rw [if_pos (decide_eq_true h), List.length_cons]
      rw [Nat.add_mul,Nat.one_mul]
      have hl : D-A+1 ≤ b i := by omega
      omega
    · rw [if_neg (by simp [h])]
      omega

theorem partition {α : Type} (rows : List α) (f : α → Bool) :
    (rows.filter f).length + (rows.filter (fun i => !(f i))).length = rows.length := by
  induction rows with
  | nil => simp
  | cons i rows ih =>
    cases hf : f i <;> simp [List.filter_cons,hf] at * <;> omega

/-- At most the fraction t/K of rows must be discarded. The quantities
A, C, M are respectively the independent, single-axis and mixed
potential charges in a full block, with D the common scaling.
Each mixed label may involve arbitrarily many other coordinates.

No independence between different forbidden cylinders is assumed. -/
theorem badBudget {α : Type} (rows : List α)
    (f : α → Bool) (b : α → Nat)
    (q K t D A C M : Nat)
    (dpos : 0<D) (hbudget : A+C+M≤D)
    (hsingle : K*D*(rows.filter f).length ≤ t*q*C)
    (hmixed : K*(rows.map b).sum ≤ t*q*M) :
    K*(rows.filter (fun i => f i || decide (D<A+b i))).length ≤ t*q := by
  let x := (rows.filter f).length
  let y := (rows.filter (fun i => decide (D<A+b i))).length
  have h₁ : K*D*x ≤ t*q*C := hsingle
  have h₂ : K*y*(D-A+1) ≤ t*q*M := by
    rw [Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (countOverflow rows b A D (by omega))) hmixed
  have hsum : C+M≤D-A := by omega
  have hxy : K*(x+y) ≤ t*q := by
    by_cases ha : A=0
    · have h₃ : K*y*D ≤ t*q*M := by
        apply Nat.le_trans _ h₂
        apply Nat.mul_le_mul_left
        omega
      have h₄ : K*x*D ≤ t*q*C := by
        simpa only [Nat.mul_assoc,Nat.mul_comm D x] using h₁
      have h₅ : (K*(x+y))*D ≤ (t*q)*D := by
        calc
          (K*(x+y))*D = K*x*D+K*y*D := by simp only [Nat.mul_add,Nat.add_mul]
          _ ≤ t*q*C+t*q*M := Nat.add_le_add h₄ h₃
          _ = t*q*(C+M) := by rw [Nat.mul_add]
          _ ≤ t*q*D := Nat.mul_le_mul_left _ (by omega)
      exact Nat.le_of_mul_le_mul_right h₅ dpos
    · let V := D-A+1
      have vpos : 0<V := by simp [V]
      have vd : V≤D := by dsimp [V]; omega
      have h₄ : K*x*V ≤ t*q*C := by
        calc
          K*x*V ≤ K*x*D := Nat.mul_le_mul_left _ vd
          _ = K*D*x := by ac_rfl
          _ ≤ _ := h₁
      have h₅ : (K*(x+y))*V ≤ (t*q)*V := by
        calc
          (K*(x+y))*V = K*x*V+K*y*V := by simp only [Nat.mul_add,Nat.add_mul]
          _ ≤ t*q*C+t*q*M := Nat.add_le_add h₄ h₂
          _ = t*q*(C+M) := by rw [Nat.mul_add]
          _ ≤ t*q*V := Nat.mul_le_mul_left _ (by dsimp [V]; omega)
      exact Nat.le_of_mul_le_mul_right h₅ vpos
  exact Nat.le_trans (Nat.mul_le_mul_left K (countUnion rows f
    (fun i => decide (D<A+b i)))) hxy

def good {α : Type} (f : α → Bool) (b : α → Nat) (A D : Nat) (i : α) : Bool :=
    !(f i || decide (D<A+b i))

/-- The retained fraction is at least (K-t)/K, and the recursive budget
is preserved on every retained row. Choosing a uniform good row
therefore costs at most K/(K-t) in conditional density. -/
theorem propagation {α : Type} (rows : List α)
    (f : α → Bool) (b : α → Nat)
    (q K t D A C M : Nat) (hr : rows.length=q)
    (dpos : 0<D) (hbudget : A+C+M≤D)
    (hsingle : K*D*(rows.filter f).length ≤ t*q*C)
    (hmixed : K*(rows.map b).sum ≤ t*q*M) :
    (K-t)*q ≤ K*(rows.filter (good f b A D)).length ∧
    ∀ i ∈ rows.filter (good f b A D), f i=false ∧ A+b i≤D := by
  have hb := badBudget rows f b q K t D A C M dpos hbudget hsingle hmixed
  have hp := partition rows (fun i => f i || decide (D<A+b i))
  have hg : K*q =
      K*(rows.filter (fun i => f i || decide (D<A+b i))).length +
      K*(rows.filter (good f b A D)).length := by
    unfold good
    rw [← Nat.mul_add, hp, hr]
  constructor
  · rw [Nat.sub_mul]
    omega
  · intro i hi
    have hi' := (List.mem_filter.mp hi).2
    unfold good at hi'
    cases hf : f i <;> simp [hf] at hi'
    exact ⟨rfl, by omega⟩

/-- The potential criterion produces a good successor whenever the
coordinate is nonempty and its allowed discard threshold is <1. -/
theorem successor {α : Type} (rows : List α) (f : α → Bool) (b : α → Nat)
    (q K t D A C M : Nat) (hr : rows.length=q) (qp : 0<q) (cap : t<K)
    (dpos : 0<D) (hbudget : A+C+M≤D)
    (hsingle : K*D*(rows.filter f).length ≤ t*q*C)
    (hmixed : K*(rows.map b).sum ≤ t*q*M) :
    ∃ i ∈ rows, f i=false ∧ A+b i≤D := by
  obtain ⟨hc, hs⟩ := propagation rows f b q K t D A C M hr dpos hbudget hsingle hmixed
  generalize he : rows.filter (good f b A D) = l at hc hs
  cases l with
  | nil =>
    simp at hc
    have hp : 0<(K-t)*q := Nat.mul_pos (by omega) qp
    omega
  | cons i l =>
    have hm : i ∈ rows.filter (good f b A D) := by rw [he]; simp
    exact ⟨i, (List.mem_filter.mp hm).1, hs i (by simp)⟩

/-- Arbitrary finite depth: no bounded number of coordinates is required.
Every viable state supplies the previous algebraic budget. -/
theorem viablePath {α : Type} (next : Nat → α → List α)
    (live : Nat → α → Prop) (N d : Nat) (root : α)
    (start : live d root)
    (step : ∀ k s, live k s → ∃ v ∈ next k s, live (k+1) v) :
    ∃ s, live (d+N) s := by
  induction N generalizing d root with
  | zero => simpa using Exists.intro root start
  | succ N ih =>
    obtain ⟨v, _, hv⟩ := step d root start
    obtain ⟨z,hz⟩ := ih (d+1) v hv
    refine ⟨z,?_⟩
    have e : d+(N+1)=d+1+N := by omega
    rw [e]
    exact hz

end EP273.DensePotential
