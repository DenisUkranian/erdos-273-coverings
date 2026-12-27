import Fees

/-! Two rates for an arbitrary partition of a set of labels. This version
applies also to every integer mixture of such price vectors. -/
namespace EP273.Distortion.Fees
set_option autoImplicit false
set_option maxHeartbeats 3500000

theorem increment (sq : Bool) (w t x y X : Nat) (h : x ≤ X) :
    cost sq w t (x+y) ≤ cost sq w t x + cost sq w (t-X) y +
      (if sq then y*(2*w*X) else 0) := by
  cases sq
  · simp only [cost,Bool.false_eq_true,if_false,Nat.add_zero,← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  · simp only [cost,if_true]
    rw [Nat.add_mul, Nat.mul_add x, Nat.mul_add y, Nat.mul_add w, Nat.mul_add w,
      Nat.mul_add w]
    have u := Nat.mul_le_mul_left w (Nat.mul_le_mul_right y h)
    rw [show y*(2*w*X) = w*(X*y)+w*(X*y) by
      rw [← Nat.two_mul];ac_rfl, Nat.mul_comm y x]
    omega

theorem twoRates (sq : Bool) (w t x y X Y a b : Nat) (hx : x≤X) (hy : y≤Y)
    (first : cost sq w t X ≤ X*a)
    (second : cost sq w (t-X) Y + (if sq then Y*(2*w*X) else 0) ≤ Y*b) :
    cost sq w t (x+y) ≤ x*a+y*b := by
  have f := share sq w t x X a hx first
  have h := increment sq w t x y X hx
  cases sq
  · simp only [Bool.false_eq_true,if_false,Nat.add_zero] at h second
    exact Nat.le_trans h (Nat.add_le_add f (share _ _ _ _ _ b hy second))
  · simp only [if_true] at h second
    have g := share true w (t-X) y Y (b-2*w*X) hy (by rw [Nat.mul_sub];omega)
    by_cases e : y=0
    · subst y
      simpa using f
    have hi : 2*w*X ≤ b := Nat.le_of_mul_le_mul_left
      (Nat.le_trans (Nat.le_add_left _ _) second) (by omega)
    rw [Nat.mul_sub] at g
    have t1 := Nat.mul_le_mul_left y hi
    omega

def dominates (m : Model) (base : List Nat) (p : Nat → Nat) :=
  ∀ s : List Nat, s ⊆ base → s.Nodup → objective m s ≤ wt s p

theorem common (m : Model) (base : List Nat) (rate : Nat → Nat)
    (cap : ∀ i ∈ m.states, cost (m.square i) (m.weight i) (m.threshold i)
      (wt base (m.entry i)) ≤ wt base (m.entry i) * rate i) :
    dominates m base (column m rate) := by
  intro s sub nd
  rw [← swap]
  apply wtMono
  intro i hi
  exact share _ _ _ _ _ _ (wtSub _ _ _ nd (fun _ h => sub h)) (cap i hi)

theorem divided (m : Model) (base : List Nat) (b : Nat → Bool) (r t : Nat → Nat)
    (caps : ∀ i ∈ m.states, let X := wt (base.filter b) (m.entry i)
                              let Y := wt (base.filter (fun d => !b d)) (m.entry i)
                              cost (m.square i) (m.weight i) (m.threshold i) X ≤ X*r i ∧
                              cost (m.square i) (m.weight i) (m.threshold i-X) Y +
                                (if m.square i then Y*(2*m.weight i*X) else 0) ≤ Y*t i) :
    dominates m base (fun d => if b d then column m r d else column m t d) := by
  intro s sub nd
  have eq : wt s (fun d => if b d then column m r d else column m t d) =
      wt (s.filter b) (column m r) + wt (s.filter (fun d => !b d)) (column m t) := by
    clear sub nd
    induction s with
    | nil => simp [wt]
    | cons x s ih =>
      cases e : b x <;> simp only [List.filter_cons,e,Bool.not_true,Bool.not_false,
        Bool.false_eq_true,if_true,if_false,wt,ih] <;> omega
  rw [eq,← swap,← swap,← wtPlus]
  apply wtMono
  intro i hi
  have g (p : Nat → Bool) : wt (s.filter p) (m.entry i) ≤ wt (base.filter p) (m.entry i) := by
    apply wtSub _ _ _ (nd.sublist List.filter_sublist)
    intro x hx
    have j := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub j.1,j.2⟩
  rw [partition s b (m.entry i)]
  exact twoRates _ _ _ _ _ _ _ _ _ (g b) (g _) (caps i hi).1 (caps i hi).2

theorem mix (m : Model) (base : List Nat) (p q r : Nat → Nat)
    (hp : dominates m base p) (hq : dominates m base q)
    (a b : Nat) (pos : 0<a+b)
    (up : ∀ d ∈ base, p d*a + q d*b ≤ r d*(a+b)) : dominates m base r := by
  intro s sub nd
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [Nat.mul_add (objective m s)]
  apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_right a (hp s sub nd))
    (Nat.mul_le_mul_right b (hq s sub nd)))
  rw [wtTimes,wtTimes,← wtPlus,wtTimes]
  exact wtMono _ _ _ (fun d h => up d (sub h))

theorem validFrom (m : Model) (base : List Nat) (p : Nat → Nat) (fee : Nat)
    (hp : dominates m base p) : valid m base fee (wt base (fun d => p d - fee)) := by
  intro s sub nd
  exact Nat.le_trans (hp s sub nd) (Nat.le_trans (billed s p fee)
    (Nat.add_le_add_left (wtSub _ _ _ nd (fun _ h => sub h)) _))

end EP273.Distortion.Fees
