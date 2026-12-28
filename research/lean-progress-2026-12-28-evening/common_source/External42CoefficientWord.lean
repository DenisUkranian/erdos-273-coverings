import PackedReciprocal
import PackedDStage43

/-! Production coefficient-word arithmetic at source SP=2^52,
Q=2^48, SCALE=16. Denominator-specific reciprocal precision uses
small multipliers and fits the same 128-bit lanes. -/
namespace EP273.External42CoefficientWord
open EP273.ConditionalHinge
open EP273.PrefixCore
open EP273.PackedLanes
open EP273.CRTWheelPacked
open EP273.PackedRowTransport
open EP273.PackedHinge
open EP273.PackedLawRow
open EP273.PackedReciprocal
open EP273.SparseRouteMasks
set_option autoImplicit false

def precision (d : Nat) : Nat := d.log2+56

theorem reciprocal_fit (w c d : Nat)
    (hw : w<2^54) (hc : c<2^11) (hd : 0<d) (hD : d<2^35) :
    precision d≤128 ∧ w*d<2^(precision d) ∧
    w*ceilDiv (2^(precision d)*c) d<2^128 ∧
    w*((2^(precision d)*c)/d)+(2^(precision d)-1)<2^128 := by
  let s:=precision d
  have hlog : d.log2<35 := (Nat.log2_lt (by omega : d≠0)).2 hD
  have hs : s≤90 := by unfold s precision; omega
  have hsR : 2^s≤2^90 := Nat.pow_le_pow_right (by decide) hs
  have hmax := Nat.lt_log2_self (n:=d)
  have hmin := Nat.log2_self_le (by omega : d≠0)
  have h1 : w*d<2^s := by
    have h1a := Nat.mul_lt_mul_of_pos_right hw hd
    have h1b := Nat.mul_lt_mul_of_pos_left hmax (Nat.two_pow_pos 54)
    have he : 2^54*2^(d.log2+1)=2^(d.log2+55) := by
      rw [←Nat.pow_add]
      congr 1
      omega
    rw [he] at h1b
    have hpow : 2^(d.log2+55)≤2^s :=
      Nat.pow_le_pow_right (by decide) (by unfold s precision; omega)
    exact Nat.lt_of_lt_of_le (Nat.lt_trans h1a h1b) hpow
  have h2 : 2^s*c≤d*(2^56*c) := by
    have hm:=Nat.mul_le_mul_right (2^56*c) hmin
    unfold s precision
    rw [Nat.pow_add,Nat.mul_assoc]
    exact hm
  have hM := (ceil_le_iff (2^s*c) d (2^56*c) hd).2 (by simpa [Nat.mul_comm d] using h2)
  -- floor is never larger than its rounded-up counterpart.
  have hfloor : (2^s*c)/d≤2^56*c := by
    apply Nat.le_trans _ hM
    unfold ceilDiv
    exact Nat.le_add_right _ _
  have hbnd : 2^56*c≤2^67 := by
    have hh:=Nat.mul_le_mul_left (2^56) (Nat.le_of_lt hc)
    simpa [←Nat.pow_add] using hh
  have hprod : w*ceilDiv (2^s*c) d≤2^121 :=
    by
      have hh:=Nat.mul_le_mul (Nat.le_of_lt hw) (Nat.le_trans hM hbnd)
      simpa [←Nat.pow_add] using hh
  have hprod2 : w*((2^s*c)/d)≤2^121 := by
    have hh:=Nat.mul_le_mul (Nat.le_of_lt hw) (Nat.le_trans hfloor hbnd)
    simpa [←Nat.pow_add] using hh
  refine ⟨by omega,h1,?_,?_⟩
  · exact Nat.lt_of_le_of_lt hprod (by decide)
  · have hh:=Nat.add_le_add hprod2 (show 2^s-1≤2^90 from by omega)
    exact Nat.lt_of_le_of_lt hh (by decide)

/-- Exact source coefficient word, arbitrary input denominator. -/
def floorWord (P c d : Nat) : Nat :=
  let s:=precision d
  ((P*ceilDiv (2^s*c) d)>>>s) &&& fastFloorMask 128 s lanes

def ceilWord (P c d : Nat) : Nat :=
  let s:=precision d
  ((P*((2^s*c)/d)+fastFloorMask 128 (128-s) lanes)>>>s) &&&
    fastFloorMask 128 s lanes

theorem floorWord_digit (P c d i : Nat)
    (hP : P<2^(128*lanes)) (hi : i<lanes)
    (hw : ∀ j<lanes,digit P 128 j<2^54) (hc : c<2^11)
    (hd : 0<d) (hD : d<2^35) :
    digit (floorWord P c d) 128 i=digit P 128 i*c/d := by
  let xs:=unpack P 128 lanes
  have hp:=pack_unpack P 128 lanes (by decide) hP
  change pack 128 xs=P at hp
  have hl : xs.length=lanes := by simp [xs,unpack]
  have hm : ∀ w∈xs,w<2^54 := by
    intro w h
    change w∈(List.range lanes).map (fun j=>digit P 128 j) at h
    obtain ⟨j,hj,he⟩:=List.mem_map.mp h
    rw [←he]
    exact hw j (List.mem_range.mp hj)
  have hr:=packed_recip_floor 128 (precision d) c d xs
    (reciprocal_fit 0 c d (by decide) hc hd hD).1 hd
    (fun w hw=>(reciprocal_fit w c d (hm w hw) hc hd hD).2.1)
    (fun w hw=>(reciprocal_fit w c d (hm w hw) hc hd hD).2.2.1)
  rw [hp,hl] at hr
  change (((P*ceilDiv (2^precision d*c) d)>>>precision d) &&& laneMask 128 (precision d) lanes)=_ at hr
  rw [←fastFloorMask_correct _ _ _ (by decide)] at hr
  unfold floorWord
  rw [hr,digit_pack _ _ _ (by
    intro w hm'
    obtain ⟨v,hv,he⟩:=List.mem_map.mp hm'
    rw [←he]
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _)
      (by have h:=Nat.mul_le_mul (Nat.le_of_lt (hm v hv)) (Nat.le_of_lt hc); exact Nat.lt_of_le_of_lt h (by decide)))]
  unfold xs unpack
  rw [List.map_map,List.getElem?_map,List.getElem?_eq_getElem (by simp [hi])]
  simp

theorem ceilWord_digit (P c d i : Nat)
    (hP : P<2^(128*lanes)) (hi : i<lanes)
    (hw : ∀ j<lanes,digit P 128 j<2^54) (hc : c<2^11)
    (hd : 0<d) (hD : d<2^35) :
    digit (ceilWord P c d) 128 i=ceilDiv (digit P 128 i*c) d := by
  let xs:=unpack P 128 lanes
  have hp:=pack_unpack P 128 lanes (by decide) hP
  change pack 128 xs=P at hp
  have hl : xs.length=lanes := by simp [xs,unpack]
  have hm : ∀ w∈xs,w<2^54 := by
    intro w h
    change w∈(List.range lanes).map (fun j=>digit P 128 j) at h
    obtain ⟨j,hj,he⟩:=List.mem_map.mp h
    rw [←he]
    exact hw j (List.mem_range.mp hj)
  have hs := (reciprocal_fit 0 c d (by decide) hc hd hD).1
  have hr:=packed_recip_ceil 128 (precision d) c d xs hs hd
    (fun w hw=>(reciprocal_fit w c d (hm w hw) hc hd hD).2.1)
    (fun w hw=>(reciprocal_fit w c d (hm w hw) hc hd hD).2.2.2)
  rw [hp,hl] at hr
  have hb : fastFloorMask 128 (128-precision d) lanes=
      pack 128 (List.replicate lanes (2^precision d-1)) := by
    rw [fastFloorMask_correct _ _ _ (by decide)]
    unfold laneMask
    have hh : 128-(128-precision d)=precision d := by omega
    rw [hh]
  unfold packedShiftFloor at hr
  rw [←hb,←fastFloorMask_correct _ _ _ (by decide)] at hr
  unfold ceilWord
  rw [hr,digit_pack _ _ _ (by
    intro w hm'
    obtain ⟨v,hv,he⟩:=List.mem_map.mp hm'
    rw [←he]
    unfold ceilDiv
    have hh:=Nat.div_le_self (v*c) d
    have h2 := Nat.mul_le_mul (Nat.le_of_lt (hm v hv)) (Nat.le_of_lt hc)
    split <;> omega)]
  unfold xs unpack
  rw [List.map_map,List.getElem?_map,List.getElem?_eq_getElem (by simp [hi])]
  simp

#print axioms reciprocal_fit
#print axioms floorWord_digit
#print axioms ceilWord_digit
end EP273.External42CoefficientWord
