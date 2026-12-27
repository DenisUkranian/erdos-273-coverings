import Budget
import Alignment

/-! A cost per retained label for a mixture of exact and quadratic charges.
The state weights can absorb all common denominators. -/
namespace EP273.Distortion.Fees
set_option autoImplicit false
set_option maxHeartbeats 3000000

def cost (sq : Bool) (w t x : Nat) :=
  if sq then w*(x*x) else w*(x-t)

def slope (sq : Bool) (w t x : Nat) :=
  if sq then w*(x+x) else if t<x then w else 0

theorem marginal (sq : Bool) (w t x y z : Nat) (h : x+y ≤ z) :
    cost sq w t (x+y) ≤ cost sq w t x + y * slope sq w t z := by
  cases sq
  · simp only [cost,slope,Bool.false_eq_true,if_false]
    by_cases g : t<z
    · rw [if_pos g,Nat.mul_comm y,←Nat.mul_add]
      exact Nat.mul_le_mul_left w (by omega)
    · simp [Nat.sub_eq_zero_of_le (show x+y≤t by omega),g]
  · simp only [cost,slope,if_true]
    rw [Nat.mul_left_comm y,←Nat.mul_add]
    apply Nat.mul_le_mul_left
    have a := Nat.mul_le_mul_left y (show x+(x+y) ≤ z+z by omega)
    rw [Nat.add_mul, Nat.mul_add x, Nat.mul_comm x y]
    rw [Nat.mul_add y x] at a
    omega

theorem share (sq : Bool) (w t x z r : Nat) (h : x≤z) (cap : cost sq w t z ≤ z*r) :
    cost sq w t x ≤ x*r := by
  by_cases p : 0<z
  · apply Nat.le_of_mul_le_mul_left _ p
    refine Nat.le_trans (m:=x*cost sq w t z) ?_ ?_
    · simp only [cost]
      split
      · rw [Nat.mul_left_comm z,Nat.mul_left_comm x w]
        apply Nat.mul_le_mul_left
        rw [←Nat.mul_assoc z x, Nat.mul_comm z x, Nat.mul_assoc x z, Nat.mul_comm z x]
        exact Nat.mul_le_mul_left x (Nat.mul_le_mul_right z h)
      · rw [Nat.mul_left_comm z,Nat.mul_left_comm x w]
        apply Nat.mul_le_mul_left
        rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm z x]
        exact Nat.sub_le_sub_left (Nat.mul_le_mul_right t h) _
    · rw [Nat.mul_left_comm z]
      exact Nat.mul_le_mul_left x cap
  · have : x=0 := by omega
    simp [cost,this]

structure Model where
  states : List Nat
  square : Nat → Bool
  weight : Nat → Nat
  threshold : Nat → Nat
  entry : Nat → Nat → Nat

def objective (m : Model) (s : List Nat) :=
  wt m.states fun i => cost (m.square i) (m.weight i) (m.threshold i) (wt s (m.entry i))

def column (m : Model) (rate : Nat → Nat) (d : Nat) :=
  wt m.states fun i => m.entry i d * rate i

def valid (m : Model) (base : List Nat) (fee budget : Nat) :=
  ∀ s : List Nat, s ⊆ base → s.Nodup → objective m s ≤ s.length*fee+budget

theorem swap (m : Model) (s : List Nat) (r : Nat → Nat) :
    wt m.states (fun i => wt s (m.entry i) * r i) = wt s (column m r) := by
  simp only [wtTimes,column]
  rw [wtSwap]
  rfl

theorem billed (s : List Nat) (a : Nat → Nat) (fee : Nat) :
    wt s a ≤ s.length*fee + wt s (fun i => a i - fee) := by
  induction s with
  | nil => simp [wt]
  | cons x s ih => rw [wt,wt,List.length_cons,Nat.succ_mul]; omega

/-- Any upper rates at the full load give a certificate for all subsets. -/
theorem price (m : Model) (base : List Nat) (rate : Nat → Nat) (fee : Nat)
    (cap : ∀ i ∈ m.states, cost (m.square i) (m.weight i) (m.threshold i)
      (wt base (m.entry i)) ≤ wt base (m.entry i) * rate i) :
    valid m base fee (wt base (fun d => column m rate d - fee)) := by
  intro s sub nd
  refine Nat.le_trans (m:=wt s (column m rate)) ?_ ?_
  · rw [←swap]
    apply wtMono
    intro i hi
    exact share _ _ _ _ _ _ (wtSub _ _ _ nd (fun _ h => sub h)) (cap i hi)
  · exact Nat.le_trans (billed s _ fee)
      (Nat.add_le_add_left (wtSub _ _ _ nd (fun _ h => sub h)) _)

def rates (m : Model) (xs : List Nat) (i : Nat) :=
  slope (m.square i) (m.weight i) (m.threshold i) (wt xs (m.entry i))

theorem partition (s : List Nat) (b : Nat → Bool) (f : Nat → Nat) :
    wt s f = wt (s.filter b) f + wt (s.filter (fun x => !(b x))) f := by
  induction s with
  | nil => simp [wt]
  | cons a s ih =>
    cases e : b a <;> simp only [List.filter_cons,e,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,if_true,if_false,wt,ih] <;> omega

/-- Removing any batch whose marginal costs fit the fee preserves the budget. -/
theorem restore (m : Model) (base kept : List Nat) (fee budget : Nat)
    (small : ∀ d ∈ base, d ∉ kept → column m (rates m base) d ≤ fee)
    (rest : valid m kept fee budget) : valid m base fee budget := by
  intro s sub nd
  let b := fun d => decide (d ∈ kept)
  let left := s.filter b
  let right := s.filter (fun d => !(b d))
  have main : objective m s ≤ objective m left + wt right (column m (rates m base)) := by
    unfold objective
    rw [←swap,←wtPlus]
    apply wtMono
    intro i _
    have eq : wt s (m.entry i) = wt left (m.entry i) + wt right (m.entry i) :=
      partition s b _
    have ub := wtSub (m.entry i) _ _ nd (fun _ h => sub h)
    rw [eq] at ub ⊢
    exact marginal _ _ _ _ _ _ ub
  have a := rest left (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)
    (nd.sublist List.filter_sublist)
  have y : wt right (column m (rates m base)) ≤ right.length*fee := by
    rw [←sumConstant (s:=right) (fun _ => fee) fee (by simp)]
    apply wtMono
    intro i hi
    obtain ⟨g,k⟩ := List.mem_filter.mp hi
    apply small i (sub g)
    simpa [b] using k
  have sz : s.length*fee = left.length*fee+right.length*fee := by
    have z := partition s b (fun _ => fee)
    rw [sumConstant _ fee (by simp),sumConstant _ fee (by simp),sumConstant _ fee (by simp)] at z
    exact z
  omega

/-- Numerical premise over the actual redistribution loss. -/
def comparison (a : RS) (l : List Nat) (L : Nat) (t : List Step) : Prop :=
  100000000000000 * totalLoss a l L t ≤
    (8572573531002 + 80000000 * (labels t).length) * (L * scale t)

/-- The two external comparisons imply the count, for any legal schedule. -/
theorem necessary (a : Nat → Int) (l : List Nat) (L : Nat) (t : List Step)
    (pos : 0<L) (dv : ∀ m ∈ l, m ∣ L) (ok : legal L t)
    (cv : coversZ a (l ++ labels t))
    (init : 12 * L ≤ 125 * missed (fun m => (a m % (m : Int)).toNat) l L)
    (bill : comparison (fun m => (a m % (m : Int)).toNat) l L t) :
    12843 ≤ (labels t).length := by
  let u := fun m => (a m % (m : Int)).toNat
  have h : 9600000000000 * (L * scale t) ≤ 100000000000000 * totalLoss u l L t := by
    unfold totalLoss
    rw [coverLoss _ _ _ _ dv ok (restrictNat a _ cv)]
    have g := Nat.mul_le_mul_right (scale t) init
    rw [Nat.mul_assoc,Nat.mul_assoc] at g
    change 12 * (L * scale t) ≤ 125 * (missed u l L * scale t) at g
    change 9600000000000 * (L * scale t) ≤ 100000000000000 * (missed u l L * scale t)
    omega
  have z := Nat.le_of_mul_le_mul_right (Nat.le_trans h bill) (Nat.mul_pos pos (scalePos _ _ ok))
  omega

end EP273.Distortion.Fees
