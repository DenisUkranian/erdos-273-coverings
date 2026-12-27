import Wheel
namespace EP273.Gap
set_option autoImplicit false

theorem moveGrowth (x y w v : Nat) (hy : 0<y) (h : x≤y)
    (g : 3*y*y*v ≤ (3*y*y+12*y+8)*w) :
    3*x*x*v ≤ (3*x*x+12*x+8)*w := by
  have mon : x*x*(12*y+8) ≤ y*y*(12*x+8) := by
    rw [Nat.mul_add,Nat.mul_add]
    apply Nat.add_le_add _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul h h))
    apply Nat.le_trans _ (Nat.le_trans (Nat.mul_le_mul_left (x*y*12) h) _)
    · exact Nat.le_of_eq (by ac_rfl)
    · exact Nat.le_of_eq (by ac_rfl)
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hy hy)
  apply Nat.le_trans _ (Nat.le_trans (Nat.mul_le_mul_left (x*x) g) _)
  · exact Nat.le_of_eq (by ac_rfl)
  · rw [← Nat.mul_assoc,← Nat.mul_assoc]
    apply Nat.mul_le_mul_right
    rw [Nat.add_assoc,Nat.add_assoc (3*x*x),Nat.mul_add,Nat.mul_add (y*y)]
    exact Nat.add_le_add (Nat.le_of_eq (by ac_rfl)) mon

/-- Charges and running weights can be cleared by any common positive denominator. -/
def traceAfter (N : Nat) (w : Nat) : List Nat → List Entry → Prop
  | [], [] => True
  | q::qs, e::s =>
    prime q ∧ N<q ∧
    3*(q-1)*(q-1)*e.fee ≤ 4*w ∧
    3*(q-1)*(q-1)*e.next ≤ (3*(q-1)*(q-1)+12*(q-1)+8)*w ∧
    traceAfter N e.next qs s
  | _, _ => False

abbrev trace := traceAfter 20000000

theorem traceBoundAfter (N : Nat) (largeN : 20000000 ≤ N) (seen qs : List Nat) (w : Nat) (s : List Entry)
    (nd : seen.Nodup) (prior : ∀ p ∈ seen, prime p ∧ N<p)
    (ordered : ∀ p ∈ seen, ∀ q ∈ qs, p<q) (sort : qs.Pairwise (· < ·))
    (valid : traceAfter N w qs s) :
    admissible (N-30030 + 5*seen.length) w s := by
  induction qs generalizing seen w s with
  | nil =>
    cases s with
    | nil => trivial
    | cons => exact False.elim valid
  | cons q qs ih =>
    cases s with
    | nil => exact False.elim valid
    | cons e s =>
      obtain ⟨hp,large,c,g,v⟩ := valid
      have lt := fun p h => ordered p h q (by simp)
      have hx := spacingAfter N largeN q large seen nd (fun p h => ⟨(prior p h).1,(prior p h).2,lt p h⟩)
      have hs := List.pairwise_cons.mp sort
      have hnd : (q::seen).Nodup := List.nodup_cons.mpr
        ⟨fun h => Nat.lt_irrefl q (lt _ h),nd⟩
      have r := ih (q::seen) _ _ hnd (by
        intro p h
        rcases List.mem_cons.mp h with rfl|a
        · exact ⟨hp,large⟩
        · exact prior _ a) (by
        intro p h i hi
        rcases List.mem_cons.mp h with rfl|a
        · exact hs.1 _ hi
        · exact ordered _ a _ (by simp [hi])) hs.2 v
      rw [List.length_cons,Nat.mul_add,Nat.mul_one,← Nat.add_assoc] at r
      exact ⟨Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left 3 hx) hx)) c,
        moveGrowth _ _ _ _ (by omega) hx g,r⟩

theorem unboundedAfter (N : Nat) (largeN : 20000000 ≤ N)
    (qs : List Nat) (w : Nat) (s : List Entry)
    (sort : qs.Pairwise (· < ·)) (valid : traceAfter N w qs s)
    (x : Nat) (eq : x = N-30030) (hx : 616 ≤ x) :
    20*x*bill s ≤ 27*w := by
  have h := traceBoundAfter N largeN [] qs w s (by simp) (by simp) (by simp) sort valid
  rw [List.length_nil, Nat.mul_zero, Nat.add_zero, ← eq] at h
  exact telescope x w s hx h

theorem traceBound (seen qs : List Nat) (w : Nat) (s : List Entry)
    (nd : seen.Nodup) (prior : ∀ p ∈ seen, prime p ∧ 20000000<p)
    (ordered : ∀ p ∈ seen, ∀ q ∈ qs, p<q) (sort : qs.Pairwise (· < ·))
    (valid : trace w qs s) :
    admissible (20000000-30030 + 5*seen.length) w s :=
  traceBoundAfter 20000000 (Nat.le_refl _) seen qs w s nd prior ordered sort valid

theorem unbounded (qs : List Nat) (w : Nat) (s : List Entry)
    (sort : qs.Pairwise (· < ·)) (valid : trace w qs s) :
    20*(20000000-30030)*bill s ≤ 27*w := by
  exact tail w s (traceBound [] qs w s (by simp) (by simp) (by simp) sort valid)


end EP273.Gap
