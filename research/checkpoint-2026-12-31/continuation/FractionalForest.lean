/- A weighted union bound for projected gcd groups.  Arithmetic is in
nonnegative integer units (e.g. T = 10^12).  The mathematical use requires
conditional group marginals constant on each gcd fibre. -/

/-- Adding a child whose parent is already in the accumulated sum.
A root has parent occupancy zero. -/
theorem fractional_forest_step (S p x T : Nat)
    (hp : p ≤ S) (hpT : p ≤ T) (hx : x ≤ T) :
    (S - T) + (p + x - T) ≤ S + x - T := by omega

/-- Telescoping the previous inequality across an ordered forest.
The list of additions records child and earlier parent occupancies.
For roots the parent occupancy can be zero. -/
def forestMass (xs : List (Nat × Nat)) : Nat :=
  (xs.map Prod.fst).sum

def forestCredit (T : Nat) (xs : List (Nat × Nat)) : Nat :=
  (xs.map (fun v => v.1 + v.2 - T)).sum

theorem fractional_forest_fold (T S : Nat) (xs : List (Nat × Nat))
    (legal : ∀ i, i < xs.length →
      (xs[i]!).1 ≤ T ∧ (xs[i]!).2 ≤ T ∧
      (xs[i]!).2 ≤ S + forestMass (xs.take i)) :
    (S - T) + forestCredit T xs ≤ S + forestMass xs - T := by
  induction xs generalizing S with
  | nil => simp [forestMass, forestCredit]
  | cons a xs ih =>
    have h0 := legal 0 (by simp)
    simp [forestMass] at h0
    have htail : ∀ i, i < xs.length →
      (xs[i]!).1 ≤ T ∧ (xs[i]!).2 ≤ T ∧
      (xs[i]!).2 ≤ S + a.1 + forestMass (xs.take i) := by
      intro i hi
      have h := legal (i+1) (by simp; omega)
      simpa [forestMass, Nat.add_assoc] using h
    have ht := ih (S + a.1) htail
    have hs := fractional_forest_step S a.2 a.1 T h0.2.2 h0.2.1 h0.1
    simp only [forestMass, forestCredit, List.map_cons, List.sum_cons] at ht ⊢
    omega

/-- Worst-case overlap and top-occupancy deficits pay the unconditional
two-group credit h = (a+b-T)_+. -/
theorem deficit_credit (T a b x y : Nat)
    (hx : x ≤ a) (hy : y ≤ b) :
    a + b - T ≤ (a - x) + (b - y) + (x+y-T) := by omega

/-- No-cover is monotone in the underlying surviving set. With an
unchanged roster of unused moduli, a proof for the smaller live set
excludes a covering of a larger live set. -/
theorem nocover_live_containment {X Family : Type}
    (legal : Family → Prop) (covered : Family → X → Prop)
    (small large : X → Prop)
    (incl : ∀ x, small x → large x)
    (proved : ∀ f, legal f → ¬ (∀ x, small x → covered f x)) :
    ∀ f, legal f → ¬ (∀ x, large x → covered f x) := by
  intro f hlegal hcover
  exact proved f hlegal (fun x hx => hcover x (incl x hx))

#print axioms fractional_forest_step
#print axioms fractional_forest_fold
#print axioms deficit_credit
#print axioms nocover_live_containment
