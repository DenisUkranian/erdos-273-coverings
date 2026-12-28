import SlotRouting

/-! Exact per-lane semantics of the compressed external42 D/E route.
A bitwise transport theorem alone is insufficient if its existential
source index could depend on the bit. Here modular cancellation and
the proved CRT index inverse identify ONE source lane for the whole
integer digit. -/
namespace EP273.PackedRowTransport
open EP273.PackedLanes
open EP273.CRTWheelPacked
open EP273.SlotRouting
open EP273.PrefixGate
set_option autoImplicit false

def digit (P b i : Nat) : Nat := (P/2^(b*i))%2^b

theorem digit_bit (P b i j : Nat) :
    (digit P b i).testBit j=(decide (j<b) && P.testBit (b*i+j)) := by
  unfold digit
  rw [Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow,Nat.add_comm j (b*i)]

theorem digit_pack (b i : Nat) (xs : List Nat) (hx : ∀ x∈xs,x<2^b) :
    digit (pack b xs) b i=xs[i]?.getD 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [digit_bit]
  by_cases hj : j<b
  · simp [hj,pack_bit b i j xs hj hx]
  · have hl : xs[i]?.getD 0<2^b := by
      by_cases hi : i<xs.length
      · rw [List.getElem?_eq_getElem hi]
        exact hx _ (List.getElem_mem hi)
      · rw [List.getElem?_eq_none (by omega)]
        exact Nat.two_pow_pos _
    have hpow : 2^b≤2^j := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hl hpow)]
    simp [hj]

theorem source_unique (x i r s : Nat) (hu : Nat.gcd x W=1)
    (hr : r<lanes) (hs : s<lanes)
    (hm : (unitAt r*x)%W=unitAt i) (hn : (unitAt s*x)%W=unitAt i) : r=s := by
  apply unitAt_injective r s hr hs
  apply mod_mul_cancel_small W (unitAt r) (unitAt s) x
  · exact Nat.mod_lt _ (by decide)
  · exact Nat.mod_lt _ (by decide)
  · rw [Nat.gcd_comm W x]
    exact hu
  · rw [hm,hn]

/-- Pointwise lane transport under a unit shift, with unique source. -/
theorem wheelMultiply_digit (P b x i : Nat) (hb : 0<b)
    (hi : i<lanes) (hu : Nat.gcd x W=1) :
    ∃ r<lanes,(unitAt r*x)%W=unitAt i ∧
      digit (wheelMultiply P b x) b i=digit P b r := by
  obtain ⟨r,hr,hm,hbit⟩ := wheelMultiply_bit P b x i 0 hb hi hb hu
  refine ⟨r,hr,hm,?_⟩
  apply Nat.eq_of_testBit_eq
  intro j
  rw [digit_bit,digit_bit]
  by_cases hj : j<b
  · obtain ⟨s,hs,hn,hjbit⟩ := wheelMultiply_bit P b x i j hb hi hj hu
    have he := source_unique x i r s hu hr hs hm hn
    simp [hj,hjbit,he]
  · simp [hj]

theorem maskedUnitRotate_digit (P b x i : Nat) (f : Nat→Bool)
    (hb : 0<b) (hi : i<lanes) (hu : Nat.gcd x W=1) :
    ∃ r<lanes,(unitAt r*x)%W=unitAt i ∧
      digit (wheelMultiply (P &&& indexedMask b lanes f) b x) b i =
        if f r then digit P b r else 0 := by
  obtain ⟨r,hr,hm,hbit⟩ := maskedUnitRotate P b x i 0 f hb hi hb hu
  refine ⟨r,hr,hm,?_⟩
  apply Nat.eq_of_testBit_eq
  intro j
  rw [digit_bit]
  by_cases hj : j<b
  · obtain ⟨s,hs,hn,hjbit⟩ := maskedUnitRotate P b x i j f hb hi hj hu
    have he := source_unique x i r s hu hr hs hm hn
    rw [←he] at hjbit
    cases hf : f r <;> simp [hj,hjbit,hf,digit_bit]
  · cases hf : f r <;> simp [hj,hf,digit_bit]

/-- If a whole packed row contains valid products, the common
atom multiplication/scale floor is exactly the per-key source round. -/
theorem packedRound_digit (b s a i : Nat) (xs : List Nat)
    (hs : s≤b) (hx : ∀ x∈xs,x*a<2^b) :
    digit (packedShiftFloor (pack b xs*a) b s xs.length) b i=
      xs[i]?.getD 0*a/2^s := by
  rw [packedMulFloor_correct b s a xs hs hx]
  have hbound : ∀ x∈xs.map (fun x=>x*a/2^s),x<2^b := by
    intro z hz
    obtain ⟨x,hm,he⟩:=List.mem_map.mp hz
    rw [←he]
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (hx x hm)
  rw [digit_pack b i _ hbound,List.getElem?_map]
  cases h : xs[i]? <;> simp

/-- Positive-power exact E→E target slot. All masks are applied to the
rounded source slot zero; every output lane is the source lane if and
only if the exact quotient remains inside the specified target slot. -/
theorem retainedSlot_digit (P b q j t i : Nat)
    (hb : 0<b) (hi : i<lanes) (hu : Nat.gcd (q^j) W=1) :
    ∃ r<lanes,(unitAt r*q^j)%W=unitAt i ∧
      digit (wheelMultiply (P &&& surviveMask b q j t) b (q^j)) b i =
        if unitAt r*q^j≤240000 ∧ slot (unitAt r*q^j)=t then digit P b r else 0 := by
  obtain ⟨r,hr,hm,hd⟩ := maskedUnitRotate_digit P b (q^j) i
    (fun i=>decide (unitAt i*q^j≤240000 ∧ slot (unitAt i*q^j)=t)) hb hi hu
  exact ⟨r,hr,hm,by simpa [surviveMask] using hd⟩

theorem overflowSlot0_digit (P b q j i : Nat)
    (hb : 0<b) (hi : i<lanes) (hu : Nat.gcd (q^j) W=1) :
    ∃ r<lanes,(unitAt r*q^j)%W=unitAt i ∧
      digit (wheelMultiply (P &&& overflowMask0 b q j) b (q^j)) b i =
        if 240000<unitAt r*q^j then digit P b r else 0 := by
  obtain ⟨r,hr,hm,hd⟩ := maskedUnitRotate_digit P b (q^j) i
    (fun i=>decide (240000<unitAt i*q^j)) hb hi hu
  exact ⟨r,hr,hm,by simpa [overflowMask0] using hd⟩

#print axioms source_unique
#print axioms wheelMultiply_digit
#print axioms maskedUnitRotate_digit
#print axioms packedRound_digit
#print axioms retainedSlot_digit
#print axioms overflowSlot0_digit
end EP273.PackedRowTransport
