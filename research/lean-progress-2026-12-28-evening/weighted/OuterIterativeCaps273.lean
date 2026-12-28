import OuterAdaptiveNormalization273
namespace EP273.CliqueLLL
set_option autoImplicit false
set_option maxHeartbeats 0

theorem iterative_atom_trim (P : Adaptive) (y : Nat) :
    P.a y*P.Z*P.C≤P.a y*P.h := by
  calc
    _=P.a y*P.base := by unfold Adaptive.base; ac_rfl
    _≤_ := Nat.mul_le_mul_left _ (Nat.le_max_left _ _)

theorem iterative_good_lower (P Q : Adaptive)
    (ha : Q.atoms=P.atoms) (hw : ∀ y∈P.atoms,Q.a y=P.a y*P.Z)
    (hz : ∀ y∈P.atoms,Q.z y*P.Z≤P.z y*Q.Z) :
    P.good*Q.Z≤Q.good := by
  unfold Adaptive.good goodNumerator
  rw [ha,←nsum_mul]
  apply nsum_mono
  intro y hy
  rw [hw y hy]
  have h1:=P.hz y hy
  have h2:=Q.hz y (ha.symm ▸ hy)
  have h3 : (P.Z-P.z y)*Q.Z≤P.Z*(Q.Z-Q.z y) := by
    rw [Nat.sub_mul,Nat.mul_sub]
    have hh := hz y hy
    simp only [Nat.mul_comm (Q.z y) P.Z,Nat.mul_comm P.Z Q.Z] at hh ⊢
    omega
  calc
    _=P.a y*((P.Z-P.z y)*Q.Z) := by ac_rfl
    _≤P.a y*(P.Z*(Q.Z-Q.z y)) := Nat.mul_le_mul_left _ h3
    _=_ := by ac_rfl

theorem iterative_deficit_mono (P Q : Adaptive)
    (ha : Q.atoms=P.atoms) (hc : Q.C=P.h)
    (hw : ∀ y∈P.atoms,Q.a y=P.a y*P.Z)
    (hz : ∀ y∈P.atoms,Q.z y*P.Z≤P.z y*Q.Z) :
    (Q.base-Q.good)*P.base≤(P.base-P.good)*Q.base := by
  have hg:=iterative_good_lower P Q ha hw hz
  have hb : Q.base=P.h*Q.Z := by unfold Adaptive.base; rw [hc]
  by_cases h:P.good≤P.base
  · have hb' : Q.base=P.base*Q.Z := by rw [hb,show P.h=P.base from Nat.max_eq_left h]
    have hh : Q.base-Q.good≤(P.base-P.good)*Q.Z := by rw [hb',Nat.sub_mul]; omega
    calc
      _≤((P.base-P.good)*Q.Z)*P.base := Nat.mul_le_mul_right _ hh
      _=(P.base-P.good)*Q.base := by rw [hb']; ac_rfl
  · have hh : Q.base≤Q.good := by rw [hb,show P.h=P.good from Nat.max_eq_right (by omega)]; exact hg
    rw [Nat.sub_eq_zero_of_le hh,Nat.zero_mul]
    exact Nat.zero_le _

theorem finite_deficit_iteration (G B : Nat→Nat) (hB : ∀ t,0<B t)
    (hstep : ∀ t,G (t+1)*B t≤G t*B (t+1)) (n : Nat) :
    G n*B 0≤G 0*B n := by
  induction n with
  | zero=>exact Nat.le_refl _
  | succ n ih=>
    apply Nat.le_of_mul_le_mul_right _ (hB n)
    calc
      _=(G (n+1)*B n)*B 0 := by ac_rfl
      _≤(G n*B (n+1))*B 0 := Nat.mul_le_mul_right _ (hstep n)
      _=(G n*B 0)*B (n+1) := by ac_rfl
      _≤(G 0*B n)*B (n+1) := Nat.mul_le_mul_right _ ih
      _=_ := by ac_rfl

#print axioms iterative_atom_trim
#print axioms iterative_deficit_mono
#print axioms finite_deficit_iteration
end EP273.CliqueLLL
