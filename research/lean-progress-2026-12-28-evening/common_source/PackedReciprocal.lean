import External42PackedAllStages

/-! Exact division by a non-power-of-two constant in packed lanes.
A reciprocal is rounded the opposite way from the desired quotient.
If w*d<R, its error is strictly below 1/d, so it cannot cross any
integer boundary of w*c/d. No approximation or native reduction
is used in the proof. -/
namespace EP273.PackedReciprocal
open EP273.ConditionalHinge
open EP273.PrefixCore
open EP273.PackedLanes
open EP273.PackedRowTransport
open EP273.PackedHinge
open EP273.PackedStageWidths
open EP273.PackedLawRow
open EP273.SparseRouteMasks
set_option autoImplicit false

theorem floor_small (a d : Nat) (hd : 0<d) :
    a<d*(a/d)+d := by
  have hh:=Nat.div_add_mod a d
  have hr:=Nat.mod_lt a hd
  omega

theorem ceil_small (a d : Nat) (hd : 0<d) :
    d*ceilDiv a d<a+d := by
  unfold ceilDiv
  have hh:=Nat.div_add_mod a d
  by_cases h : a%d=0
  · rw [if_pos h,Nat.add_zero]
    omega
  · rw [if_neg h,Nat.mul_add,Nat.mul_one]
    omega

theorem floor_reciprocal_exact (w c d R : Nat)
    (hd : 0<d) (hR : 0<R) (hfit : w*d<R) :
    w*ceilDiv (R*c) d/R=w*c/d := by
  by_cases hw : w=0
  · simp [hw]
  · let k:=w*c/d
    let M:=ceilDiv (R*c) d
    have hlo : d*M≥R*c := ceil_ge _ _ hd
    have hhi : d*M<R*c+d := ceil_small _ _ hd
    have hflo : d*k≤w*c := floor_le _ _
    have hfhi : w*c<d*k+d := floor_small _ _ hd
    have h1:=Nat.mul_le_mul_left w hlo
    have h2:=Nat.mul_le_mul_left R hflo
    have hlow : k*R≤w*M := by
      have hh : d*(k*R)≤d*(w*M) := by
        exact Nat.le_trans
          (by simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h2)
          (by simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h1)
      exact Nat.le_of_mul_le_mul_left hh hd
    have hHi:=Nat.mul_lt_mul_of_pos_left hhi (by omega : 0<w)
    rw [Nat.mul_add] at hHi
    have hHi2 : d*(w*M)<R*(w*c)+w*d := by
      simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hHi
    have hprev : w*c+1≤d*k+d := by omega
    have hnext:=Nat.mul_le_mul_left R hprev
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_add] at hnext
    have hh : d*(w*M)<d*((k+1)*R) := by
      have he : d*((k+1)*R)=R*(d*k)+R*d := by
        rw [Nat.add_mul,Nat.mul_add,Nat.one_mul]
        simp [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
      rw [he]
      omega
    have hupper : w*M<(k+1)*R := (Nat.mul_lt_mul_left hd).1 hh
    change w*M/R=k
    apply (Nat.div_eq_iff hR).2
    rw [Nat.add_one_mul] at hupper
    omega

theorem ceil_reciprocal_exact (w c d R : Nat)
    (hd : 0<d) (hR : 0<R) (hfit : w*d<R) :
    ceilDiv (w*((R*c)/d)) R=ceilDiv (w*c) d := by
  by_cases hw : w=0
  · simp [hw,ceilDiv]
  · let k:=ceilDiv (w*c) d
    let M:=R*c/d
    have hlo : d*M≤R*c := floor_le _ _
    have hhi : R*c<d*M+d := floor_small _ _ hd
    have hflo : w*c≤d*k := ceil_ge _ _ hd
    have h1:=Nat.mul_le_mul_left w hlo
    have h2:=Nat.mul_le_mul_left R hflo
    have hupper : w*M≤k*R := by
      have hh : d*(w*M)≤d*(k*R) := by
        exact Nat.le_trans
          (by simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h1)
          (by simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h2)
      exact Nat.le_of_mul_le_mul_left hh hd
    have hU := (ceil_le_iff (w*M) R k hR).2 hupper
    change ceilDiv (w*M) R=k
    apply Nat.le_antisymm hU
    by_cases hk : k=0
    · simp [hk]
    · have hx : (k-1)*d<w*c := by
        have hn : ¬k≤k-1 := by omega
        exact Nat.lt_of_not_ge (fun h=>hn ((ceil_le_iff (w*c) d (k-1) hd).2 h))
      have hHi:=Nat.mul_lt_mul_of_pos_left hhi (by omega : 0<w)
      rw [Nat.mul_add] at hHi
      have hHi2 : R*(w*c)<d*(w*M)+w*d := by
        simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hHi
      have hnext:=Nat.mul_le_mul_left R (show (k-1)*d+1≤w*c from by omega)
      rw [Nat.mul_add,Nat.mul_one] at hnext
      have hL : d*((k-1)*R)<d*(w*M) := by
        have he : d*((k-1)*R)=R*((k-1)*d) := by simp [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
        rw [he]
        omega
      have hl : (k-1)*R<w*M := (Nat.mul_lt_mul_left hd).1 hL
      by_cases h : k≤ceilDiv (w*M) R
      · exact h
      · have hh := (ceil_le_iff (w*M) R (k-1) hR).1 (by omega : ceilDiv (w*M) R≤k-1)
        omega

/-- Exact packed floor of w*c/d using a reciprocal at radix 2^s.
The lane product bound is explicit. -/
theorem packed_recip_floor (b s c d : Nat) (xs : List Nat)
    (hs : s≤b) (hd : 0<d)
    (hfit : ∀ w∈xs,w*d<2^s)
    (hB : ∀ w∈xs,w*ceilDiv (2^s*c) d<2^b) :
    packedShiftFloor (pack b xs*ceilDiv (2^s*c) d) b s xs.length=
      pack b (xs.map (fun w=>w*c/d)) := by
  rw [packedMulFloor_correct _ _ _ _ hs hB]
  apply congrArg (pack b)
  apply List.map_congr_left
  intro w hw
  exact floor_reciprocal_exact w c d (2^s) hd (Nat.two_pow_pos _) (hfit w hw)

/-- Exact packed ceiling via lower reciprocal and per-lane bias.
Every bias is a separate lane value, not a single scalar offset. -/
theorem packed_recip_ceil (b s c d : Nat) (xs : List Nat)
    (hs : s≤b) (hd : 0<d)
    (hfit : ∀ w∈xs,w*d<2^s)
    (hB : ∀ w∈xs,w*((2^s*c)/d)+(2^s-1)<2^b) :
    packedShiftFloor (pack b xs*((2^s*c)/d)+pack b (List.replicate xs.length (2^s-1)))
      b s xs.length=pack b (xs.map (fun w=>ceilDiv (w*c) d)) := by
  let M:=2^s*c/d
  let B:=2^s-1
  have hsum : pack b xs*M+pack b (List.replicate xs.length B)=
      pack b (xs.map (fun w=>w*M+B)) := by
    rw [pack_mul,pack_add _ _ _ (by simp)]
    have hh := zip_replicate_map (xs.map (fun x=>x*M)) B (fun x y=>x+y)
    simp only [List.length_map] at hh
    rw [hh,List.map_map]
    rfl
  change packedShiftFloor (pack b xs*M+pack b (List.replicate xs.length B)) b s xs.length=_
  rw [hsum,←List.length_map (fun w=>w*M+B)]
  rw [packedShiftFloor_correct _ _ _ hs (by
    intro z hz
    obtain ⟨w,hw,he⟩:=List.mem_map.mp hz
    rw [←he]
    exact hB w hw)]
  rw [List.map_map]
  apply congrArg (pack b)
  apply List.map_congr_left
  intro w hw
  change (w*M+B)/2^s=_
  have he : w*M+B=w*M+2^s-1 := by
    unfold B
    have hp:=Nat.two_pow_pos s
    omega
  rw [he,←ceil_formula _ _ (Nat.two_pow_pos _)]
  exact ceil_reciprocal_exact w c d (2^s) hd (Nat.two_pow_pos _) (hfit w hw)

#print axioms floor_reciprocal_exact
#print axioms ceil_reciprocal_exact
#print axioms packed_recip_floor
#print axioms packed_recip_ceil
end EP273.PackedReciprocal
