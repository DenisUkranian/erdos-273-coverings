import OuterCanonicalInventory273
import ProjectionCRT273
namespace EP273.CliqueLLL
open EP273.Reduction
set_option autoImplicit false
set_option maxHeartbeats 0

theorem canonical_prod_append (a b : List Nat) :
    prodNat (a++b)=prodNat a * prodNat b := by
  induction a with
  | nil => simp [prodNat]
  | cons x xs ih => simp [prodNat,ih,Nat.mul_assoc]

theorem coordinateOK_suffix (a b : List Nat) (h : CoordinateOK (a++b)) :
    CoordinateOK b := by
  induction a with
  | nil => exact h
  | cons x xs ih => exact ih h.2.2

theorem coordinateOK_member_pos (ds : List Nat) (h : CoordinateOK ds)
    (d : Nat) (hd : d∈ds) : 0<d := by
  induction ds with
  | nil => simp at hd
  | cons a ds ih =>
    rcases List.mem_cons.mp hd with he|he
    · exact he.symm ▸ h.1
    · exact ih h.2.2 he

theorem actualSupport_empty_gcd_one (coords : List Nat) (dim : Nat→Nat)
    (a : Class) (hzero : actualSupport coords dim a=[])
    (hpos : ∀ p∈coords,0<dim p) (p : Nat) (hp : p∈coords) :
    projectionDiv a (dim p)=1 := by
  have hpos' : 0 < projectionDiv a (dim p) := Nat.gcd_pos_of_pos_right _ (hpos p hp)
  by_cases h : 1<projectionDiv a (dim p)
  · have hm : p∈actualSupport coords dim a := by simp [actualSupport,hp,h]
    rw [hzero] at hm
    simp at hm
  · omega

theorem canonical_prod_map_one (xs : List Nat) (f : Nat→Nat)
    (h : ∀ x∈xs, f x=1) : prodNat (xs.map f)=1 := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    simp [prodNat,h p (by simp),ih (fun x hx=>h x (by simp [hx]))]

/-- If the canonical exterior support is empty and the full CRT period
is a multiple of the original modulus, the modulus divides the inner
period. This uses exact coprime divisor factorization, not enumeration. -/
theorem empty_outer_support_inner_divides
    (coords inner : List Nat) (dim : Nat→Nat) (a : Class)
    (hCRT : CoordinateOK (coords.map dim++inner))
    (hd : a.modulus∣prodNat (coords.map dim++inner))
    (hzero : actualSupport coords dim a=[]) :
    a.modulus∣prodNat inner := by
  have hpos : ∀ p∈coords,0<dim p := by
    intro p hp
    exact coordinateOK_member_pos _ hCRT _ (List.mem_append.mpr
      (Or.inl (List.mem_map.mpr ⟨p,hp,rfl⟩)))
  have hon : prodNat ((coords.map dim).map (Nat.gcd a.modulus))=1 := by
    rw [List.map_map]
    exact canonical_prod_map_one coords (Nat.gcd a.modulus ∘ dim)
      (fun p hp=>actualSupport_empty_gcd_one coords dim a hzero hpos p hp)
  have he := divisor_coord_product a.modulus (coords.map dim++inner) hCRT hd
  rw [List.map_append,canonical_prod_append,hon,Nat.one_mul] at he
  have hinner := coordinateOK_suffix (coords.map dim) inner hCRT
  rw [←gcd_coord_product a.modulus inner hinner] at he
  rw [he]
  exact Nat.gcd_dvd_right _ _

def innerPointSlots (inner : List Nat) (n : Nat) : List (Nat×Nat) :=
  inner.map (fun d=>(d,n%d))

/-- Upstream inner mask/measure proof supplies an actual survivor n of
all moduli dividing the inner period. The canonical inventory's zero
support obligation then follows automatically from CRT arithmetic. -/
theorem zeroAvoid_of_actual_inner_survivor
    (xs : List Class) (coords inner : List Nat) (dim : Nat→Nat) (n : Nat)
    (hCRT : CoordinateOK (coords.map dim++inner))
    (hperiod : ∀ a∈xs,a.modulus∣prodNat (coords.map dim++inner))
    (hsurv : ∀ a∈xs,a.modulus∣prodNat inner→¬ Hits a n) :
    ∀ a∈xs,fixedCompatible a (innerPointSlots inner n)→actualSupport coords dim a≠[] := by
  intro a ha hc hz
  have hd:=empty_outer_support_inner_divides coords inner dim a hCRT (hperiod a ha) hz
  apply hsurv a ha hd
  have hinner := coordinateOK_suffix (coords.map dim) inner hCRT
  apply (divisor_coordinate_hit inner hinner a.modulus n a.residue hd).mpr
  unfold coordMap
  rw [List.map_map,List.map_map]
  apply List.map_congr_left
  intro d hd'
  have hslot : (d,n%d)∈innerPointSlots inner n :=
    List.mem_map.mpr ⟨d,hd',rfl⟩
  have hcomp:=hc (d,n%d) hslot
  change (n%d)%projectionDiv a d=a.residue%projectionDiv a d at hcomp
  unfold projectionDiv at hcomp
  rw [Nat.mod_mod_of_dvd n (Nat.gcd_dvd_right _ _)] at hcomp
  exact hcomp

#print axioms empty_outer_support_inner_divides
#print axioms zeroAvoid_of_actual_inner_survivor
end EP273.CliqueLLL
