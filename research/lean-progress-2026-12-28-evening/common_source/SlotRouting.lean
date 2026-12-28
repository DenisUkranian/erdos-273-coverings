import CRTWheelPacked

/-! Exact finite-slot compression for the external42 E histogram.
Use the quotient by W as the slot, rather than an unverified sorted
static roster. There are only 16 possible slots for v≤240000, and
only quotient-zero exact divisors can survive any positive exponent
transition q≥31. The upper slots all route to D. -/
namespace EP273.SlotRouting
open EP273.PackedLanes
open EP273.CRTWheelPacked
set_option autoImplicit false

def slot (v : Nat) : Nat := v/W
def lane (v : Nat) : Nat := indexOf (v%W)
def decode (s i : Nat) : Nat := W*s+unitAt i

theorem slots16 (v : Nat) (hv : v≤240000) : slot v<16 := by
  unfold slot W
  apply (Nat.div_lt_iff_lt_mul (by decide : 0<15015)).2
  omega

theorem decode_exact (v : Nat) (hu : Nat.gcd v W=1) :
    lane v<lanes ∧ decode (slot v) (lane v)=v := by
  have hu' : Nat.gcd (v%W) W=1 := by
    rw [←Nat.gcd_rec W v,Nat.gcd_comm W v,hu]
  have ⟨hl,hv⟩ := unitAt_index (v%W) (Nat.mod_lt _ (by decide)) hu'
  exact ⟨hl,by unfold decode slot lane; rw [hv]; exact Nat.div_add_mod v W⟩

theorem slot_positive_overflow (v q j : Nat) (hq : 31≤q) (hj : 0<j)
    (hs : 0<slot v) : 240000<v*q^j := by
  have hv : W≤v := by
    unfold slot at hs
    have hq := (Nat.le_div_iff_mul_le (by decide : 0<W)).1 hs
    simpa using hq
  have hpow : q≤q^j := by
    have hh := Nat.pow_le_pow_right (show 1≤q from by omega) (show 1≤j from by omega)
    simpa using hh
  have hh := Nat.mul_le_mul hv (Nat.le_trans hq hpow)
  have hlarge : 240000<W*31 := by decide
  exact Nat.lt_of_lt_of_le hlarge hh

/-- The only potential positive-power E→E transition comes from
source slot zero. This is why quotient slots are cheap to transport. -/
theorem surviving_positive_slot_zero (v q j : Nat) (hq : 31≤q) (hj : 0<j)
    (hv : v*q^j≤240000) : slot v=0 := by
  by_cases h : slot v=0
  · exact h
  · have hh := slot_positive_overflow v q j hq hj (by omega)
    omega

theorem surviving_positive_source_small (v q j : Nat) (hq : 31≤q) (hj : 0<j)
    (hv : v*q^j≤240000) : v<W := by
  have hh := surviving_positive_slot_zero v q j hq hj hv
  unfold slot at hh
  have h : v/W<1 := by omega
  have hp := (Nat.div_lt_iff_lt_mul (by decide : 0<W)).1 h
  simpa using hp

def surviveMask (b q j t : Nat) : Nat :=
  indexedMask b lanes (fun i=>decide
    (unitAt i*q^j≤240000 ∧ slot (unitAt i*q^j)=t))

def overflowMask0 (b q j : Nat) : Nat :=
  indexedMask b lanes (fun i=>decide (240000<unitAt i*q^j))

/-- For any unit shift, masking before rotation routes exactly the
selected source bits to the destination residue. -/
theorem maskedUnitRotate (P b x i j : Nat) (f : Nat→Bool)
    (hb : 0<b) (hi : i<lanes) (hj : j<b) (hu : Nat.gcd x W=1) :
    ∃ r<lanes,(unitAt r*x)%W=unitAt i ∧
      (wheelMultiply (P &&& indexedMask b lanes f) b x).testBit (b*i+j)=
        (P.testBit (b*r+j)&&f r) := by
  obtain ⟨r,hr,hm,hbit⟩ := wheelMultiply_bit (P &&& indexedMask b lanes f) b x i j hb hi hj hu
  refine ⟨r,hr,hm,?_⟩
  rw [hbit,Nat.testBit_and,indexedMask_bit b lanes r j f hr hj]

/-- All upper slots from an E atom are overflow for a positive power.
For slot zero, exactly one retained slot or the overflow branch is
selected. These predicates are disjoint and exhaustive. -/
theorem slotRoute_partition (v q j : Nat) (hq : 31≤q) (hj : 0<j) :
    (240000<v*q^j) ∨
      (slot v=0 ∧ slot (v*q^j)<16 ∧ v*q^j≤240000) := by
  by_cases h : v*q^j≤240000
  · exact Or.inr ⟨surviving_positive_slot_zero v q j hq hj h,slots16 _ h,h⟩
  · exact Or.inl (by omega)

theorem retainedSlot_unique (v q j t u : Nat)
    (ht : slot (v*q^j)=t) (hu : slot (v*q^j)=u) : t=u := ht.symm.trans hu

/-- The exact residue of vq^j equals multiplication in the wheel,
regardless of the quotient slot. -/
theorem slot_residue_transport (v x : Nat) (hu : Nat.gcd v W=1) :
    (v*x)%W=(unitAt (lane v)*x)%W := by
  have hu' : Nat.gcd (v%W) W=1 := by
    rw [←Nat.gcd_rec W v,Nat.gcd_comm W v,hu]
  have h := (unitAt_index (v%W) (Nat.mod_lt _ (by decide)) hu').2
  unfold lane
  rw [h,Nat.mul_mod (v%W) x W,Nat.mod_mod,←Nat.mul_mod]

#print axioms slots16
#print axioms decode_exact
#print axioms surviving_positive_slot_zero
#print axioms maskedUnitRotate
#print axioms slotRoute_partition
#print axioms slot_residue_transport
end EP273.SlotRouting
