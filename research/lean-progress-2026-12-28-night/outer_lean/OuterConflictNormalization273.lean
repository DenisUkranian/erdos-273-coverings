import OuterConflictArbitraryRect273
namespace EP273.CliqueLLL
set_option autoImplicit false
set_option maxHeartbeats 0

/-- Exact rational normalization of one arbitrary nonuniform real cap
measure with the conflict-specific atom discounts. -/
structure ConflictAxis where
  atoms : List Nat
  events : List Nat
  bad : Nat→Nat→Bool
  a : Nat→Nat
  C : Nat
  num : Nat→Nat
  den : Nat→Nat
  hC : 0<C
  hnum : ∀ e,num e<den e

def ConflictAxis.raw (A : ConflictAxis) (y : Nat) : Nat :=
  A.a y*prod (fun e=>A.den e-A.num e) (A.events.filter (A.bad y))*prod A.den (A.events.filter (fun e=> !A.bad y e))
def ConflictAxis.base (A : ConflictAxis) : Nat := A.C*prod A.den A.events
def ConflictAxis.good (A : ConflictAxis) : Nat := nsum A.raw A.atoms
def ConflictAxis.total (A : ConflictAxis) : Nat := max A.base A.good
def ConflictAxis.dummy (A : ConflictAxis) : Nat := A.total-A.good

theorem conflict_axis_base_pos (A : ConflictAxis) : 0<A.base :=
  Nat.mul_pos A.hC (prod_pos _ _ (fun e _=>by have:=A.hnum e; omega))
theorem conflict_axis_total_pos (A : ConflictAxis) : 0<A.total :=
  Nat.lt_of_lt_of_le (conflict_axis_base_pos A) (Nat.le_max_left _ _)
theorem conflict_axis_total_exact (A : ConflictAxis) : nsum A.raw A.atoms+A.dummy=A.total := by
  change A.good+(A.total-A.good)=A.total
  have h:A.good≤A.total := Nat.le_max_right _ _
  omega

theorem lop_prod_append (f : Nat→Nat) (xs ys : List Nat) : prod f (xs++ys)=prod f xs*prod f ys := by
  induction xs with
  | nil=>simp [prod]
  | cons x xs ih=>change f x*prod f (xs++ys)=(f x*prod f xs)*prod f ys; rw [ih,Nat.mul_assoc]

/-- Raw integer weight divided by max(base, discounted real mass)
implements sigma=1/max(1,K), and proves the exact atom cap. -/
theorem conflict_axis_atom_cap (A : ConflictAxis) (y : Nat) :
    A.raw y*A.C*prod A.den (A.events.filter (A.bad y))≤
      A.total*A.a y*prod (fun e=>A.den e-A.num e) (A.events.filter (A.bad y)) := by
  have hp:=conflicts_partition_perm (fun _=>A.bad y) 0 A.events
  have hh:=lop_prod_perm A.den _ _ hp
  rw [lop_prod_append] at hh
  change prod A.den (A.events.filter (A.bad y))*prod A.den (A.events.filter (fun e=> !A.bad y e))=prod A.den A.events at hh
  let R:=prod (fun e=>A.den e-A.num e) (A.events.filter (A.bad y))
  let B:=prod A.den (A.events.filter (A.bad y))
  let G:=prod A.den (A.events.filter (fun e=> !A.bad y e))
  change B*G=prod A.den A.events at hh
  have hbase:A.C*(B*G)=A.base := by rw [hh]; rfl
  change (A.a y*R*G)*A.C*B≤A.total*A.a y*R
  calc
    _=(A.C*(B*G))*(A.a y*R) := by ac_rfl
    _=A.base*(A.a y*R) := by rw [hbase]
    _≤A.total*(A.a y*R) := Nat.mul_le_mul_right _ (Nat.le_max_left _ _)
    _=_ := by ac_rfl

/-- The normalized dummy weight is precisely the positive deficit of
K, scaled by the base denominator before normalization. -/
theorem conflict_axis_dummy_exact (A : ConflictAxis) : A.dummy=A.base-A.good := by
  unfold ConflictAxis.dummy ConflictAxis.total
  by_cases h:A.good≤A.base
  · rw [Nat.max_eq_left h]
  · rw [Nat.max_eq_right (by omega),Nat.sub_self,show A.base-A.good=0 by omega]

#print axioms conflict_axis_atom_cap
#print axioms conflict_axis_dummy_exact
end EP273.CliqueLLL
