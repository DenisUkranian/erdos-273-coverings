import OuterSaturatedLLL273
namespace EP273.CliqueLLL
set_option autoImplicit false
set_option maxHeartbeats 0

def goodNumerator (atoms : List Nat) (a z : Nat→Nat) (Z : Nat) : Nat :=
  nsum (fun y=>a y*(Z-z y)) atoms

def badNumerator (atoms : List Nat) (a z : Nat→Nat) : Nat :=
  nsum (fun y=>a y*z y) atoms

def capNumerator (atoms : List Nat) (a : Nat→Nat) (Z : Nat) : Nat :=
  nsum (fun y=>a y*Z) atoms

theorem nsum_add (f g : Nat→Nat) (xs : List Nat) :
    nsum (fun x=>f x+g x) xs=nsum f xs+nsum g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [nsum,List.map_cons,List.sum_cons] at *; omega

theorem cap_good_bad (atoms : List Nat) (a z : Nat→Nat) (Z : Nat)
    (hz : ∀ y∈atoms,z y≤Z) :
    capNumerator atoms a Z=goodNumerator atoms a z Z+badNumerator atoms a z := by
  unfold capNumerator goodNumerator badNumerator
  rw [←nsum_add]
  unfold nsum
  apply congrArg List.sum
  apply List.map_congr_left
  intro y hy
  rw [←Nat.mul_add,Nat.sub_add_cancel (hz y hy)]

structure Adaptive where
  atoms : List Nat
  a : Nat→Nat
  z : Nat→Nat
  C : Nat
  Z : Nat
  hC : 0<C
  hZ : 0<Z
  hz : ∀ y∈atoms,z y≤Z

def Adaptive.base (P : Adaptive) : Nat := P.C*P.Z
def Adaptive.good (P : Adaptive) : Nat := goodNumerator P.atoms P.a P.z P.Z
def Adaptive.bad (P : Adaptive) : Nat := badNumerator P.atoms P.a P.z
def Adaptive.h (P : Adaptive) : Nat := max P.base P.good
def Adaptive.muDen (P : Adaptive) : Nat := P.h+P.bad
def Adaptive.muNum (P : Adaptive) (y : Nat) : Nat := P.a y*P.Z
def Adaptive.dummy (P : Adaptive) : Nat := P.h-P.good
def Adaptive.tNum (P : Adaptive) : Nat := P.muDen
def Adaptive.tDen (P : Adaptive) : Nat := P.h

theorem adaptive_base_pos (P : Adaptive) : 0<P.base := Nat.mul_pos P.hC P.hZ
theorem adaptive_h_pos (P : Adaptive) : 0<P.h :=
  Nat.lt_of_lt_of_le (adaptive_base_pos P) (Nat.le_max_left _ _)

theorem adaptive_muDen_pos (P : Adaptive) : 0<P.muDen := by
  have := adaptive_h_pos P
  unfold Adaptive.muDen
  omega

theorem adaptive_total (P : Adaptive) :
    nsum P.muNum P.atoms+P.dummy=P.muDen := by
  have he := cap_good_bad P.atoms P.a P.z P.Z P.hz
  change nsum P.muNum P.atoms=P.good+P.bad at he
  rw [he]
  have hh : P.good≤P.h := Nat.le_max_right _ _
  unfold Adaptive.dummy Adaptive.muDen
  omega

/-- The conditional cap after multiplying by t is no larger than the
original desired cap a_y/C, denominator-cleared. -/
theorem adaptive_final_atom_cap (P : Adaptive) (y : Nat) :
    P.muNum y*P.tNum*P.C≤P.a y*P.muDen*P.tDen := by
  have hh : P.base≤P.h := Nat.le_max_left _ _
  unfold Adaptive.base at hh
  unfold Adaptive.muNum Adaptive.tNum Adaptive.tDen
  calc
    _ = (P.a y*P.muDen)*(P.C*P.Z) := by ac_rfl
    _ ≤ (P.a y*P.muDen)*P.h := Nat.mul_le_mul_left _ hh
    _ = _ := rfl

/-- Exact weighted saturation, not a uniform-density upper bound. -/
theorem adaptive_saturation_exact (P : Adaptive) :
    nsum (fun y=>P.muNum y*P.z y) P.atoms*P.tNum =
      P.muDen*P.Z*(P.tNum-P.tDen) := by
  have hs : nsum (fun y=>P.muNum y*P.z y) P.atoms=P.bad*P.Z := by
    unfold Adaptive.muNum Adaptive.bad badNumerator
    rw [←nsum_mul]
    unfold nsum
    apply congrArg List.sum
    apply List.map_congr_left
    intro y hy
    ac_rfl
  have he : P.tNum-P.tDen=P.bad := by
    unfold Adaptive.tNum Adaptive.tDen Adaptive.muDen
    omega
  rw [hs,he]
  unfold Adaptive.tNum
  ac_rfl

theorem adaptive_saturation_subset (P : Adaptive) (z' : Nat→Nat)
    (hz : ∀ y∈P.atoms,z' y≤P.z y) :
    nsum (fun y=>P.muNum y*z' y) P.atoms*P.tNum≤
      P.muDen*P.Z*(P.tNum-P.tDen) := by
  rw [←adaptive_saturation_exact]
  exact Nat.mul_le_mul_right _ (nsum_mono _ _ _ (fun y hy=>Nat.mul_le_mul_left _ (hz y hy)))

/-- Dummy mass multiplied by t is precisely the positive-part deficit
(1−g)_+, expressed without division. If g≥1 there is no dummy. -/
theorem adaptive_dummy_loss (P : Adaptive) :
    P.dummy*P.tNum*P.base=(P.base-P.good)*P.muDen*P.tDen := by
  unfold Adaptive.dummy Adaptive.tNum Adaptive.tDen
  by_cases hg : P.good≤P.base
  · have hh : P.h=P.base := Nat.max_eq_left hg
    rw [hh]
  · have hh : P.h=P.good := Nat.max_eq_right (by omega)
    have hsub : P.base-P.good=0 := by omega
    rw [hh,hsub]
    simp

#print axioms adaptive_total
#print axioms adaptive_final_atom_cap
#print axioms adaptive_saturation_exact
#print axioms adaptive_dummy_loss
end EP273.CliqueLLL

namespace EP273.CliqueLLL
set_option autoImplicit false

/-- Uniform baseline on the actual real survivor atoms. For fixed
a_y=a0, the previous uniform-density saturation criterion, restricted
to those atoms, is exactly the adaptive one. -/
theorem adaptive_uniform_saturated_budget (P : Adaptive) (a0 n : Nat)
    (ha : ∀ y∈P.atoms,P.a y=a0) (z' : Nat→Nat)
    (hz : ∀ y∈P.atoms,z' y≤P.z y) :
    (nsum z' P.atoms)*(a0*P.Z*n)*P.tNum≤
      P.Z*n*P.muDen*(P.tNum-P.tDen) := by
  have he : nsum (fun y=>P.muNum y*z' y) P.atoms =
      nsum z' P.atoms*(a0*P.Z) := by
    rw [←nsum_mul]
    unfold nsum
    apply congrArg List.sum
    apply List.map_congr_left
    intro y hy
    unfold Adaptive.muNum
    rw [ha y hy]
    ac_rfl
  have hh := adaptive_saturation_subset P z' hz
  rw [he] at hh
  calc
    _ = (nsum z' P.atoms*(a0*P.Z)*P.tNum)*n := by ac_rfl
    _ ≤ (P.muDen*P.Z*(P.tNum-P.tDen))*n := Nat.mul_le_mul_right _ hh
    _ = _ := by ac_rfl

theorem adaptive_uniform_density_exact (P : Adaptive) (a0 n y : Nat)
    (ha : P.a y=a0) :
    P.muNum y*n*P.muDen=P.muDen*(a0*P.Z*n) := by
  unfold Adaptive.muNum
  rw [ha]
  ac_rfl

#print axioms adaptive_uniform_saturated_budget
end EP273.CliqueLLL
