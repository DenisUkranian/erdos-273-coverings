import Pairs

/-! A one-coordinate rearrangement for the positive part of a weighted sum.
All masses, caps and thresholds are integers after clearing denominators. -/
namespace EP273.Distortion.Alignment
set_option autoImplicit false
set_option maxHeartbeats 2500000

def selectedWeight (w : Nat → Nat) (hits : Nat → Bool) (i : Nat) :=
  if hits i then w i else 0

theorem linear (xs : List Nat) (w : Nat → Nat) (k : Nat) :
    k * wt xs w = wt xs (fun x => k * w x) := by
  induction xs with
  | nil => simp [wt]
  | cons a xs ih => rw [wt,Nat.mul_add,ih,wt]

theorem interval (n m k : Nat) :
    wt (List.range n) (fun i => if i < m then k else 0) = min n m * k := by
  induction n with
  | zero => simp [wt]
  | succ n ih =>
    rw [List.range_succ,wtApp,ih,wt,wt,Nat.add_zero]
    by_cases h : n<m
    · rw [if_pos h,Nat.min_eq_left (Nat.le_of_lt h),Nat.min_eq_left h,Nat.succ_mul]
    · rw [if_neg h,Nat.min_eq_right (by omega),Nat.min_eq_right (by omega),Nat.add_zero]

theorem count (xs : List Nat) (u : Nat → Nat) (h : Nat → Bool) :
    wt xs (selectedWeight u h) ≤ wt xs u := by
  apply wtMono
  intro i _
  unfold selectedWeight
  split <;> omega

theorem mass (xs : List Nat) (u : Nat → Nat) (h : Nat → Bool) (k : Nat) :
    wt xs (fun x => u x * (if h x then k else 0)) =
      wt xs (selectedWeight u h) * k := by
  rw [wtTimes]
  congr 1
  funext x
  cases e : h x <;> simp [selectedWeight,e]

theorem columns (xs labels : List Nat) (u w : Nat → Nat) (hit : Nat → Nat → Bool) :
    wt xs (fun x => u x * wt labels (selectedWeight w (hit x))) =
      wt labels (fun i => wt xs (selectedWeight u (fun x => hit x i)) * w i) := by
  simp only [linear]
  rw [wtSwap]
  congr 1
  funext i
  exact mass xs u (fun x => hit x i) (w i)

theorem excess (xs : List Nat) (u z : Nat → Nat) (t : Nat) :
    let v := selectedWeight u (fun x => decide (t < z x))
    wt xs (fun x => u x * (z x-t)) + wt xs v * t = wt xs (fun x => v x * z x) := by
  dsimp only
  rw [wtTimes,←wtPlus]
  congr 1
  funext x
  by_cases h : t < z x
  · simp only [selectedWeight,decide_eq_true h,if_true,←Nat.mul_add,
      Nat.sub_add_cancel (Nat.le_of_lt h)]
  · simp [selectedWeight,h,Nat.sub_eq_zero_of_le (Nat.le_of_not_lt h)]

theorem top (labels : List Nat) (w b : Nat → Nat) (t D k : Nat) (h : k ≤ D) :
    wt labels (fun i => min k (b i) * w i) ≤
      wt (List.range D) (fun j =>
        wt labels (selectedWeight w (fun i => decide (j < b i))) - t) + k*t := by
  let z := fun j => wt labels (selectedWeight w (fun i => decide (j < b i)))
  have g : wt labels (fun i => min k (b i)*w i) = wt (List.range k) z := by
    unfold z
    rw [wtSwap]
    congr 1
    funext i
    simp only [selectedWeight,decide_eq_true_eq,interval]
  have f : wt (List.range k) z ≤ wt (List.range k) (fun j => z j - t) + k*t := by
    have e : wt (List.range k) (fun _ => t) = k*t := by
      rw [sumConstant _ t (by simp),List.length_range,Nat.mul_comm]
    rw [←e,←wtPlus]
    apply wtMono
    intro i _
    omega
  rw [g]
  refine Nat.le_trans f (Nat.add_le_add_right ?_ _)
  apply wtSub _ _ _ List.nodup_range
  intro i hi
  exact List.mem_range.mpr (Nat.lt_of_lt_of_le (List.mem_range.mp hi) h)

/-- The mass can be deficient. Only individual upper bounds on hit masses enter. -/
theorem align (xs labels : List Nat) (u w b : Nat → Nat) (hit : Nat → Nat → Bool)
    (t D : Nat) (total : wt xs u ≤ D)
    (bound : ∀ i ∈ labels, wt xs (selectedWeight u (fun x => hit x i)) ≤ b i) :
    wt xs (fun x => u x * (wt labels (selectedWeight w (hit x)) - t)) ≤
      wt (List.range D) (fun j =>
        wt labels (selectedWeight w (fun i => decide (j < b i))) - t) := by
  let z := fun x => wt labels (selectedWeight w (hit x))
  let v := selectedWeight u (fun x => decide (t < z x))
  have cap : wt xs v ≤ D := Nat.le_trans (count xs u _) total
  have h : wt xs (fun x => v x*z x) ≤ wt labels (fun i => min (wt xs v) (b i) * w i) := by
    unfold z
    rw [columns]
    apply wtMono
    intro i hi
    apply Nat.mul_le_mul_right
    refine Nat.le_min.mpr ⟨count xs v _,?_⟩
    refine Nat.le_trans ?_ (bound i hi)
    apply wtMono
    intro x _
    unfold v selectedWeight
    split <;> simp [selectedWeight] <;> split <;> omega
  have p := Nat.le_trans h (top labels w b t D (wt xs v) cap)
  have e := excess xs u z t
  exact Nat.le_of_add_le_add_right (Nat.le_trans (Nat.le_of_eq e) p)


structure Coord where
  size : Nat
  bound : Nat → Nat

structure Branch where
  points : List Nat
  mass : Nat → Nat
  hits : Nat → Nat → Bool

def allowed (labels : List Nat) (c : Coord) (b : Branch) :=
  wt b.points b.mass ≤ c.size ∧
    ∀ i ∈ labels, wt b.points (selectedWeight b.mass (fun x => b.hits x i)) ≤ c.bound i

/-- The branch law and the hit pattern may both depend on the entire past. -/
abbrev Policy := List Nat → Branch

def cost (labels : List Nat) (t : Nat) (p : Policy) :
    List Coord → List Nat → (Nat → Nat) → Nat
  | [], _, w => wt labels w - t
  | _::cs, h, w =>
    wt (p h).points (fun x => (p h).mass x *
      cost labels t p cs (x::h) (selectedWeight w ((p h).hits x)))

def aligned (labels : List Nat) (t : Nat) : List Coord → (Nat → Nat) → Nat
  | [], w => wt labels w - t
  | c::cs, w => wt (List.range c.size) (fun j =>
    aligned labels t cs (selectedWeight w (fun i => decide (j < c.bound i))))

def valid (labels : List Nat) (p : Policy) : List Coord → List Nat → Prop
  | [], _ => True
  | c::cs, h => allowed labels c (p h) ∧ ∀ x ∈ (p h).points, valid labels p cs (x::h)

/-- One branch followed by already aligned coordinates can also be aligned. -/
theorem push (labels : List Nat) (t : Nat) (w : Nat → Nat) (c : Coord)
    (b : Branch) (hb : allowed labels c b) (cs : List Coord) :
    wt b.points (fun x => b.mass x * aligned labels t cs (selectedWeight w (b.hits x))) ≤
      aligned labels t (c::cs) w := by
  induction cs generalizing w with
  | nil => exact align b.points labels b.mass w c.bound b.hits t c.size hb.1 hb.2
  | cons d ds ih =>
    simp only [aligned,linear]
    rw [wtSwap,wtSwap (List.range c.size)]
    apply wtMono
    intro j _
    let g := fun i => decide (j < d.bound i)
    have e (f : Nat → Bool) : selectedWeight (selectedWeight w f) g =
        selectedWeight (selectedWeight w g) f := by
      funext i
      unfold selectedWeight
      split <;> split <;> rfl
    change wt b.points (fun x => b.mass x *
      aligned labels t ds (selectedWeight (selectedWeight w (b.hits x)) g)) ≤
      wt (List.range c.size) (fun i =>
        aligned labels t ds (selectedWeight (selectedWeight w (fun k => decide (i < c.bound k))) g))
    simp only [e]
    exact ih (selectedWeight w g)

/-- Finite product rearrangement for a capped, possibly deficient, measure. -/
theorem compress (labels : List Nat) (t : Nat) (p : Policy) (cs : List Coord)
    (h : List Nat) (w : Nat → Nat) (ok : valid labels p cs h) :
    cost labels t p cs h w ≤ aligned labels t cs w := by
  induction cs generalizing h w with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    rw [cost]
    rw [valid] at ok
    refine Nat.le_trans ?_ (push labels t w c (p h) ok.1 cs)
    apply wtMono
    intro x hx
    exact Nat.mul_le_mul_left _ (ih _ _ (ok.2 x hx))

end EP273.Distortion.Alignment
