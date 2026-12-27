import DensePotential
/-! The abstract budget inequalities follow from the actual lists of
cylinder projections, with no assumptions about overlaps. -/
namespace EP273.DenseCylinders
set_option autoImplicit false

def wt {α : Type} (xs : List α) (f : α → Nat) : Nat :=
  (xs.map f).sum

theorem wt_cons {α : Type} (a : α) (xs : List α) (f : α → Nat) :
    wt (a::xs) f = f a + wt xs f := by rfl

theorem wt_add {α : Type} (xs : List α) (f g : α → Nat) :
    wt xs (fun i => f i + g i) = wt xs f + wt xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [wt_cons,ih]; omega

theorem wt_mul {α : Type} (xs : List α) (f : α → Nat) (k : Nat) :
    wt xs (fun i => k*f i) = k*wt xs f := by
  induction xs with
  | nil => simp [wt]
  | cons a xs ih => simp only [wt_cons,ih,Nat.mul_add]

theorem wt_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    wt xs (fun i => wt ys (f i)) = wt ys (fun j => wt xs (fun i => f i j)) := by
  induction xs with
  | nil =>
    change 0=wt ys (fun _ => 0)
    induction ys with
    | nil => rfl
    | cons b ys ih => rw [wt_cons,←ih,Nat.add_zero]
  | cons a xs ih =>
    rw [wt_cons,ih]
    simp only [wt_cons,wt_add]

theorem hit_sum {α : Type} (rows : List α) (p : α → Bool) (v : Nat) :
    wt rows (fun i => if p i then v else 0) = (rows.filter p).length*v := by
  induction rows with
  | nil => simp [wt]
  | cons i rows ih =>
    cases h : p i <;> simp [wt_cons,List.filter_cons,h,ih,Nat.succ_mul,Nat.add_mul]
    omega

theorem union_bound {α : Type} (rows : List α) (single : List (α → Bool)) :
    (rows.filter (fun i => single.any (fun p => p i))).length ≤
      wt single (fun p => (rows.filter p).length) := by
  induction single with
  | nil => simp [wt]
  | cons p single ih =>
    simp only [List.any_cons,wt_cons]
    exact Nat.le_trans (EP273.DensePotential.countUnion rows p
      (fun i => single.any (fun p => p i))) (Nat.add_le_add_left ih _)

def mixedRow {α : Type} (mixed : List ((α → Bool) × Nat)) (i : α) :=
  wt mixed (fun p => if p.1 i then p.2 else 0)

def mixedTotal {α : Type} (rows : List α) (mixed : List ((α → Bool) × Nat)) :=
  wt mixed (fun p => (rows.filter p.1).length*p.2)

theorem mixed_identity {α : Type} (rows : List α) (mixed : List ((α → Bool) × Nat)) :
    wt rows (mixedRow mixed) = mixedTotal rows mixed := by
  unfold mixedRow mixedTotal
  rw [wt_swap]
  congr 1
  funext p
  exact hit_sum rows p.1 p.2

/-- Scaled cylinder budget with cap 3/2: singleton labels and arbitrarily
many higher-support mixed labels may have arbitrary intersecting
first-coordinate sets. Each mixed coefficient is its entire
remaining-coordinate potential. The single-axis labels cost their
projection sizes times three. No count bound or support bound is used. -/
theorem cylinderStep {α : Type} (rows : List α)
    (single : List (α → Bool)) (mixed : List ((α → Bool) × Nat))
    (q D A : Nat) (hr : rows.length=q) (qp : 0<q) (dp : 0<D)
    (budget : q*A+3*D*wt single (fun p => (rows.filter p).length) +
          3*mixedTotal rows mixed ≤ q*D) :
    ∃ g : List α, g.Sublist rows ∧ 2*q ≤ 3*g.length ∧
      ∀ i ∈ g, single.any (fun p => p i)=false ∧
        A+mixedRow mixed i ≤ D := by
  let f := fun i => single.any (fun p => p i)
  let b := fun i => q*mixedRow mixed i
  let C := 3*D*wt single (fun p => (rows.filter p).length)
  let M := 3*mixedTotal rows mixed
  have ds : 0<q*D := Nat.mul_pos qp dp
  have hs : 3*(q*D)*(rows.filter f).length ≤ 1*q*C := by
    have hu := union_bound rows single
    dsimp [f,C]
    rw [Nat.one_mul]
    calc
      3*(q*D)*(rows.filter (fun i => single.any (fun p => p i))).length
        ≤ 3*(q*D)*wt single (fun p => (rows.filter p).length) :=
          Nat.mul_le_mul_left _ hu
      _ = _ := by ac_rfl
  have hm : 3*(rows.map b).sum ≤ 1*q*M := by
    change 3*wt rows (fun i => q*mixedRow mixed i) ≤ 1*q*(3*mixedTotal rows mixed)
    rw [wt_mul,mixed_identity,Nat.one_mul]
    exact Nat.le_of_eq (by ac_rfl)
  obtain ⟨hc,hg⟩ := EP273.DensePotential.propagation rows f b
    q 3 1 (q*D) (q*A) C M hr ds budget hs hm
  refine ⟨rows.filter (EP273.DensePotential.good f b (q*A) (q*D)),
    List.filter_sublist, by simpa using hc, ?_⟩
  intro i hi
  obtain ⟨hf,hb⟩ := hg i hi
  refine ⟨hf,?_⟩
  have hq : q*(A+mixedRow mixed i)≤q*D := by
    rw [Nat.mul_add]
    exact hb
  exact Nat.le_of_mul_le_mul_left hq qp

end EP273.DenseCylinders
