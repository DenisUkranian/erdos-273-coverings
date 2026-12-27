import Pairs

/-! A single numerical obstruction for every assignment of residue classes. -/
namespace EP273.Distortion
set_option autoImplicit false
set_option maxHeartbeats 3000000

def Step.divisor (u : Step) :=
  if u.num=u.den then 1 else 4*((u.num-u.den)*u.q)

def Step.multiplier (u : Step) :=
  if u.num=u.den then u.den * common u.q else u.num * u.num * common u.q

theorem divisorPos (u : Step) (qp : 0<u.q) (cap : u.den≤u.num) : 0<u.divisor := by
  unfold Step.divisor
  split
  · decide
  · exact Nat.mul_pos (by decide) (Nat.mul_pos (by omega) qp)

theorem stepSquare (a : RS) (x P : Nat) (u : Step) (cap : u.den≤u.num) :
    u.cost (children a x P u).length * u.divisor ≤
      (load a x P u * load a x P u) * u.multiplier := by
  let s := children a x P u
  let k := load a x P u
  have h := blocked a x P u
  have g : s.length ≤ u.q := by
    have z : s.Sublist (List.range u.q) := List.filter_sublist
    simpa using z.length_le
  unfold Step.divisor Step.multiplier
  split
  next e =>
    rw [Nat.mul_one,Step.cost,e,← Nat.mul_sub,Nat.mul_comm u.den]
    have v : k ≤ k*k := by
      cases k with
      | zero => decide
      | succ z => exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    rw [← Nat.mul_assoc (load a x P u * _)]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_trans h v))
  next _ =>
    rw [Nat.mul_comm]
    apply Nat.le_trans (quadratic u s.length k g cap h)
    exact Nat.le_of_eq (by unfold k; ac_rfl)

def blockBudget (L : Nat) (t : List Step) (u : Step) :=
  second L t u * u.multiplier / u.divisor

theorem nextLoss (a : RS) (l : List Nat) (L : Nat) (t : List Step) (u : Step)
    (lp : 0<L) (ok : legal L t) (qp : 0<u.q) (cap : u.den≤u.num)
    (dv : ∀ m ∈ u.mods, m ∣ finish L t * u.q) :
    integral a l L t (fun x => u.cost (children a x (finish L t) u).length) ≤
      blockBudget L t u := by
  apply (Nat.le_div_iff_mul_le (divisorPos u qp cap)).mpr
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (secondMoment a l L t u lp ok qp dv))
  rw [← integralTimes,← integralTimes]
  apply integralMono
  exact fun x => stepSquare _ _ _ _ cap

theorem splitLegal (L : Nat) (t : List Step) (u : Step) (ok : legal L (t ++ [u])) :
    legal L t ∧ legal (finish L t) [u] := by
  induction t generalizing L with
  | nil => exact ⟨True.intro,ok⟩
  | cons v t ih =>
    obtain ⟨p,d,c,h,w⟩ := ok
    obtain ⟨s,r⟩ := ih _ w
    exact ⟨⟨p,d,c,h,s⟩,r⟩

theorem scaleSnoc (t : List Step) (u : Step) : scale (t ++ [u]) = scale t * u.factor := by
  induction t with
  | nil => simp [scale]
  | cons v t ih => simp [scale,ih,Nat.mul_assoc]

theorem lossSnoc (a : RS) (x L : Nat) (t : List Step) (u : Step) :
    loss a x L (t ++ [u]) = loss a x L t * u.factor +
      walk a x L (fun y => u.cost (children a y (finish L t) u).length) t := by
  induction t generalizing x L with
  | nil =>
    simp only [List.nil_append,loss,scale,walk,finish]
    rw [sumConstant _ 0 (by simp)]
    simp
  | cons v t ih =>
    simp only [List.cons_append,loss,scaleSnoc,walk,finish,ih,wtPlus,← wtTimes]
    rw [Nat.mul_add,Nat.add_mul]
    simp only [Nat.mul_assoc,Nat.add_assoc]

def totalLoss (a : RS) (l : List Nat) (L : Nat) (t : List Step) :=
  wt (roots a l L) (fun x => loss a x L t)

theorem totalSnoc (a : RS) (l : List Nat) (L : Nat) (t : List Step) (u : Step) :
    totalLoss a l L (t ++ [u]) = totalLoss a l L t * u.factor +
      integral a l L t (fun y => u.cost (children a y (finish L t) u).length) := by
  simp only [totalLoss,integral,lossSnoc,wtPlus,← wtTimes]

/-- Accumulate scaled step bounds from left to right, in the same units as totalLoss. -/
def reverseBudget (L : Nat) : List Step → Nat
  | [] => 0
  | u::s => reverseBudget L s * u.factor + blockBudget L s.reverse u

def budget (L : Nat) (t : List Step) := reverseBudget L t.reverse

theorem globalBound (a : RS) (l : List Nat) (L : Nat) (t : List Step)
    (lp : 0<L) (ok : legal L t) : totalLoss a l L t ≤ budget L t := by
  suffices h : ∀ s : List Step, legal L s.reverse →
      totalLoss a l L s.reverse ≤ reverseBudget L s by
    simpa only [List.reverse_reverse,budget] using h t.reverse (by simpa using ok)
  intro s
  induction s with
  | nil =>
    intro _
    simp only [List.reverse_nil,totalLoss,loss,reverseBudget]
    rw [sumConstant _ 0 (by simp),Nat.mul_zero]
    exact Nat.le_refl _
  | cons u s ih =>
    rw [List.reverse_cons,totalSnoc,reverseBudget]
    intro legalAll
    obtain ⟨prev,qp,_,cap,dv,_⟩ := splitLegal _ _ _ legalAll
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (ih prev))
      (nextLoss a l L _ u lp prev qp cap dv)

theorem required (a : RS) (l : List Nat) (L : Nat) (t : List Step)
    (lp : 0<L) (dv : ∀ m ∈ l, m ∣ L) (ok : legal L t)
    (cv : covers a (l ++ labels t)) : missed a l L * scale t ≤ budget L t := by
  rw [← coverLoss a l L t dv ok cv]
  exact globalBound _ _ _ _ lp ok

theorem obstructionZ (a : Nat → Int) (l : List Nat) (b : Nat) (hb : 0<b)
    (nd : l.Nodup) (eligibleHead : ∀ m ∈ l, eligible m ∧ smooth m)
    (dv : ∀ m ∈ l, m ∣ size b) (t : List Step) (ok : legal (size b) t)
    (cv : coversZ a (l ++ labels t)) : size b * scale t < 50 * budget (size b) t := by
  have h := necessaryLossZ a l b hb nd eligibleHead dv t ok cv
  have z : 0 < size b := by unfold size; exact Nat.mul_pos (by decide) (Nat.mul_pos hb (by decide))
  exact Nat.lt_of_lt_of_le h (Nat.mul_le_mul_left 50
    (globalBound (fun m => (a m % (m : Int)).toNat) l _ t z ok))

end EP273.Distortion
