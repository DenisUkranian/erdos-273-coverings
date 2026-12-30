/- The weight law may depend on the current canonical prefix, but every
law must independently bound the complete family in that prefix. -/
theorem adaptive_weights_exclude {Family Prefix Weight : Type}
    (legal covers : Family → Prop) (fits : Prefix → Family → Prop)
    (valid : Weight → Prop) (certificate : Prefix → Weight → Prop)
    (sound : ∀ p w, valid w → certificate p w →
      ∀ f, legal f → fits p f → ¬ covers f)
    (prefixes : List Prefix)
    (exhaustive : ∀ f, legal f → covers f → ∃ p ∈ prefixes, fits p f)
    (choose : ∀ p ∈ prefixes, ∃ w, valid w ∧ certificate p w) :
    ∀ f, legal f → ¬ covers f := by
  intro f hf hc
  obtain ⟨p, hp, hfits⟩ := exhaustive f hf hc
  obtain ⟨w, hv, hw⟩ := choose p hp
  exact sound p w hv hw f hf hfits hc

/-- If any term contributes the remaining weight, the sum of
all contributions covers that remaining weight. -/
theorem contribution_le_sum (v : Nat) (xs : List Nat)
    (h : v ∈ xs) : v ≤ xs.sum := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.mem_cons] at h
    simp only [List.sum_cons]
    rcases h with rfl | h
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

/-- The shared discount is paid only once at each point. -/
theorem point_discount (w d : Nat) (hd : d ≤ w) (xs : List Nat)
    (hit : w - d ∈ xs) : w ≤ d + xs.sum := by
  have le := contribution_le_sum (w-d) xs hit
  have eq : d + (w-d) = w := Nat.add_sub_of_le hd
  omega

/-- Summation preserves pointwise upper bounds, for any finite list of
points.  No hypothesis of disjoint classes is used. -/
theorem sum_pointwise {P : Type} (ps : List P) (f g : P → Nat)
    (h : ∀ p ∈ ps, f p ≤ g p) :
    (ps.map f).sum ≤ (ps.map g).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h p (by simp)) (ih (by
      intro q hq
      exact h q (by simp [hq])))

#print axioms adaptive_weights_exclude
#print axioms point_discount
#print axioms sum_pointwise

theorem sum_append_nat (a b : List Nat) :
    (a ++ b).sum = a.sum + b.sum := by
  induction a with
  | nil => simp
  | cons x xs ih => simp [List.sum_cons, ih, Nat.add_assoc]

/-- Telescoping the union increments; the proof works also for a forest
with several roots (zero parent credit at each root). -/
theorem forest_telescope (n : Nat) (u g c : Nat → Nat)
    (step : ∀ i, i < n → u (i+1) + c i ≤ u i + g i) :
    u n + (List.range n |>.map c).sum ≤
      u 0 + (List.range n |>.map g).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : ∀ i, i < n → u (i+1) + c i ≤ u i + g i := by
      intro i hi
      exact step i (by omega)
    have hprev := ih hn
    have hnext := step n (by omega)
    rw [List.range_succ, List.map_append, sum_append_nat, List.map_append, sum_append_nat]
    simp only [List.map_singleton, List.sum_cons, List.sum_nil, Nat.add_zero]
    omega

#print axioms forest_telescope

/-- Fractional union bound with a cap at the top projection residue.
a is the allocated occupancy of the top bin and b the total of all
other bins. Each other bin has at most the second-largest live weight.
For c >= T the optimum upper bound is the two-bin clipped charge. -/
theorem clipped_top_two (a b c T top second : Nat)
    (ha : a ≤ T) (hab : a + b ≤ c) (hc : T ≤ c)
    (ht : second ≤ top) :
    a * top + b * second ≤ T * top + (c - T) * second := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hc
  have h1 := Nat.mul_le_mul_right second hab
  have h2 := Nat.mul_le_mul_right d ha
  simp only [Nat.add_sub_cancel_left, Nat.mul_add, Nat.add_mul] at h1 h2 ⊢
  omega

#print axioms clipped_top_two

/-- If two admissible choices of the same consumed modulus hit no live
point, both produce the same remainder. The remaining moduli are the
same; a proof for one remainder can be reused for the other. -/
theorem zero_live_remainders {X : Type} (live a b : X → Prop)
    (ha : ∀ x, live x → ¬ a x) (hb : ∀ x, live x → ¬ b x) :
    (fun x => live x ∧ ¬ a x) = (fun x => live x ∧ ¬ b x) := by
  funext x
  apply propext
  constructor
  · intro hx
    exact ⟨hx.1, hb x hx.1⟩
  · intro hx
    exact ⟨hx.1, ha x hx.1⟩

#print axioms zero_live_remainders
