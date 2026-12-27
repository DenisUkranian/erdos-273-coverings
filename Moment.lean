import Distortion

/-! A universal quadratic majorant and an additive version of the loss bound. -/
namespace EP273.Distortion
set_option autoImplicit false

theorem parabola (x y : Nat) : 4*y*(x-y) ≤ x*x := by
  by_cases g : 2*y ≤ x
  · have w := Nat.mul_le_mul_right (x-2*y) g
    have t := Nat.mul_le_mul_left y g
    have f := Nat.mul_le_mul g g
    simp only [Nat.mul_assoc,Nat.mul_left_comm y 2] at f
    rw [Nat.mul_sub, Nat.mul_sub] at w
    rw [Nat.mul_sub]
    simp only [Nat.mul_assoc, Nat.mul_left_comm x 2, Nat.mul_left_comm y 2, Nat.mul_comm x y] at t w ⊢
    omega
  · have w := Nat.mul_le_mul_right (2*y-x) (Nat.le_of_not_ge g)
    have t := Nat.mul_le_mul_left y (Nat.le_of_not_ge g)
    rw [Nat.mul_sub, Nat.mul_sub] at w
    rw [Nat.mul_sub]
    simp only [Nat.mul_assoc, Nat.mul_left_comm x 2, Nat.mul_left_comm y 2, Nat.mul_comm x y] at t w ⊢
    omega

/-- For a cap c=A/B, the fractional loss at a blocked fraction z is
at most A² z² / (4 B (A-B)). The variable k can overcount blocked children. -/
theorem quadratic (u : Step) (s k : Nat) (_h : s≤u.q) (cap : u.den≤u.num)
    (over : u.q-s≤k) :
    4*((u.num-u.den)*u.q)*u.cost s ≤
      (u.num*k)*(u.num*k)*common u.q := by
  have e : u.den*u.q-u.num*s = u.num*(u.q-s)-(u.num-u.den)*u.q := by
    rw [Nat.mul_sub,Nat.sub_mul]
    have := Nat.mul_le_mul_right u.q cap
    omega
  have t := parabola (u.num*(u.q-s)) ((u.num-u.den)*u.q)
  have y := Nat.mul_le_mul_left u.num over
  unfold Step.cost
  rw [e,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.le_trans t (Nat.mul_le_mul y y))

def capLoss (u : Step) (k : Nat) :=
  if u.num=u.den then k*u.den*common u.q else
    (u.num*k*(u.num*k)*common u.q)/(4*((u.num-u.den)*u.q))

theorem costLe (u : Step) (s k : Nat) (h : s≤u.q) (pos : 0<u.q)
    (cap : u.den≤u.num) (over : u.q-s≤k) : u.cost s ≤ capLoss u k := by
  unfold capLoss
  split
  next e =>
    unfold Step.cost
    rw [e,← Nat.mul_sub,Nat.mul_comm u.den]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ over)
  next e =>
    have d : 0<4*((u.num-u.den)*u.q) :=
      Nat.mul_pos (by decide) (Nat.mul_pos (by omega) pos)
    rw [Nat.le_div_iff_mul_le d, Nat.mul_comm (u.cost s)]
    exact quadratic u s k h cap over

def price (a : RS) (K : Nat → Nat → Step → Nat) (x L : Nat) : List Step → Nat
  | [] => 0
  | u::t =>
    let s := children a x L u
    capLoss u (K x L u) * scale t +
      u.share s.length * wt s (fun j => price a K (x+L*j) (L*u.q) t)

theorem wtMono (l : List Nat) (f g : Nat → Nat) (h : ∀ i ∈ l, f i ≤ g i) :
    wt l f ≤ wt l g := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons i l ih =>
    rw [wt,wt]
    exact Nat.add_le_add (h i (by simp)) (ih (fun j hj => h j (by simp [hj])))

theorem majorant (a : RS) (K : Nat → Nat → Step → Nat) (x L : Nat) (t : List Step)
    (ok : legal L t) (over : ∀ y N u, u.q - (children a y N u).length ≤ K y N u) :
    loss a x L t ≤ price a K x L t := by
  induction t generalizing x L with
  | nil => exact Nat.le_refl _
  | cons u t ih =>
    obtain ⟨p,_,cap,_,tl⟩ := ok
    have len : (children a x L u).length ≤ u.q := by
      have f : (children a x L u).Sublist (List.range u.q) := List.filter_sublist
      simpa using f.length_le
    simp only [loss,price]
    apply Nat.add_le_add
    · exact Nat.mul_le_mul_right _ (costLe _ _ _ len p cap (over x L u))
    · exact Nat.mul_le_mul_left _ (wtMono _ _ _ (fun j _ => ih _ _ tl))

theorem necessaryMoment (a : RS) (K : Nat → Nat → Step → Nat) (l : List Nat)
    (L : Nat) (t : List Step) (dv : ∀ m ∈ l, m ∣ L) (ok : legal L t)
    (over : ∀ y N u, u.q - (children a y N u).length ≤ K y N u)
    (cv : covers a (l ++ labels t)) :
    missed a l L * scale t ≤ wt (roots a l L) (fun x => price a K x L t) := by
  rw [← coverLoss a l L t dv ok cv]
  exact wtMono _ _ _ (fun x _ => majorant a K x L t ok over)
end EP273.Distortion
