import OuterCanonicalProjection273

namespace EP273.CliqueLLL
open EP273.Reduction
set_option autoImplicit false
set_option maxHeartbeats 0

/-- Congruences modulo comparable divisors are nested or disjoint, even
after restriction to an arbitrary subset of surviving real atoms. -/
theorem congruence_laminar_of_dvd (A : List Nat) (d₁ d₂ r₁ r₂ : Nat)
    (h : d₁∣d₂) :
    LaminarSets
      (fun y=> A.contains y && decide (y%d₁=r₁%d₁))
      (fun y=> A.contains y && decide (y%d₂=r₂%d₂)) := by
  by_cases hr : r₂%d₁=r₁%d₁
  · right; left
    intro y hy
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hy ⊢
    refine ⟨hy.1,?_⟩
    have hh:=congrArg (fun v:Nat=>v%d₁) hy.2
    simp only [Nat.mod_mod_of_dvd _ h] at hh
    exact hh.trans hr
  · right; right
    intro y hy
    have hy' : A.contains y=true ∧ y%d₁=r₁%d₁ := by simpa using hy
    by_cases hb : (A.contains y && decide (y%d₂=r₂%d₂))=true
    · have hb' : A.contains y=true ∧ y%d₂=r₂%d₂ := by simpa using hb
      have hh:=congrArg (fun v:Nat=>v%d₁) hb'.2
      simp only [Nat.mod_mod_of_dvd _ h] at hh
      exact False.elim (hr (hh.symm.trans hy'.2))
    · cases hB:(A.contains y && decide (y%d₂=r₂%d₂)) <;> simp_all

theorem laminar_symm (a b : Nat→Bool) (h : LaminarSets a b) : LaminarSets b a := by
  rcases h with h|h|h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · right; right
    intro y hy
    cases ha:a y
    · rfl
    · have hh:=h y ha
      simp [hy] at hh

/-- Every divisor of a prime power is a power of the same prime. -/
theorem canonical_prime_power_divisor (p e d : Nat) (hp : PrimeN p) (hd : d∣p^e) :
    ∃ k≤e, d=p^k := by
  induction e generalizing d with
  | zero =>
    have h := Nat.le_of_dvd (by decide : 0<1) (show d∣1 from hd)
    have hz : d≠0 := by intro he; subst d; simp at hd
    exact ⟨0,by omega,by simp; omega⟩
  | succ e ih =>
    rw [Nat.pow_succ] at hd
    obtain ⟨d1,d2,h1,h2,hr⟩ := Nat.dvd_mul.mp hd
    obtain ⟨k,hk,hk2⟩ := ih d1 h1
    rcases hp.2 d2 h2 with h|h
    · exact ⟨k,by omega,by rw [←hr,hk2,h,Nat.mul_one]⟩
    · exact ⟨k+1,by omega,by rw [←hr,hk2,h,Nat.pow_succ]⟩

theorem projection_pow_comparable (a b : Class) (p e : Nat) (hp : PrimeN p) :
    projectionDiv a (p^e)∣projectionDiv b (p^e) ∨
    projectionDiv b (p^e)∣projectionDiv a (p^e) := by
  obtain ⟨i,_,hi⟩ := canonical_prime_power_divisor p e (projectionDiv a (p^e)) hp (Nat.gcd_dvd_right _ _)
  obtain ⟨j,_,hj⟩ := canonical_prime_power_divisor p e (projectionDiv b (p^e)) hp (Nat.gcd_dvd_right _ _)
  rw [hi,hj]
  rcases Nat.le_total i j with h|h
  · left
    exact ⟨p^(j-i),by rw [←Nat.pow_add,Nat.add_sub_of_le h]⟩
  · right
    exact ⟨p^(i-j),by rw [←Nat.pow_add,Nat.add_sub_of_le h]⟩

/-- Gates in the exact canonical inventory are laminar on shared CRT axes
without any assumptions on multiplicity, residues, or exponent size. -/
theorem canonical_projection_laminar (xs : List Class) (L : LiteralEvents) (events : List Nat)
    (dim : Nat→Nat) (fixed : List (Nat×Nat))
    (C : CanonicalProjectionInventory xs L events dim fixed)
    (hpower : ∀ r∈L.space.coords,∃ p e,PrimeN p ∧ dim r=p^e)
    (i j r : Nat)
    (hri : r∈L.support i) (hrj : r∈L.support j) :
    LaminarSets (localGate L i r) (localGate L j r) := by
  obtain ⟨p,k,hp,hdim⟩ := hpower r (L.supportCoords i r hri)
  have hcompare := projection_pow_comparable (C.labelClass i) (C.labelClass j) p k hp
  rw [←hdim] at hcompare
  have hfun (l : Nat) (hrl : r∈L.support l) :
      localGate L l r = (fun y=> (L.realAtoms r).contains y && decide
        (y%projectionDiv (C.labelClass l) (dim r) =
          (C.labelClass l).residue%projectionDiv (C.labelClass l) (dim r))) := by
    funext y
    unfold localGate
    by_cases hy : y∈L.realAtoms r
    · rw [C.exactCylinder l r hrl y hy]
    · have hf : (L.realAtoms r).contains y=false := by
        cases h:(L.realAtoms r).contains y
        · rfl
        · exact False.elim (hy (List.contains_iff_mem.mp h))
      simp [hy]
  rw [hfun i hri,hfun j hrj]
  rcases hcompare with h|h
  · exact congruence_laminar_of_dvd _ _ _ _ _ h
  · exact laminar_symm _ _ (congruence_laminar_of_dvd _ _ _ _ _ h)

#print axioms congruence_laminar_of_dvd
#print axioms canonical_prime_power_divisor
#print axioms projection_pow_comparable
#print axioms canonical_projection_laminar
end EP273.CliqueLLL
