import External42Buckets

/-! Whole-residue coefficient source words. Each D row or E
quotient slot is rounded independently before any residue collision.
The threshold column depends only on q,c,N; q^2 linear term
is placed in column zero. -/
namespace EP273.External42PackedBuckets
open EP273.ConditionalHinge
open EP273.PrefixCore
open EP273.PrefixRecurrence
open EP273.PackedLanes
open EP273.CRTWheelPacked
open EP273.PackedRowTransport
open EP273.PackedLawRow
open EP273.PackedStageWidths
open EP273.External42CoefficientWord
open EP273.External42Buckets
set_option autoImplicit false

structure BucketWord where
  A1 : Nat
  B1 : Nat
  A2 : Nat

def coarseWord (P q c N : Nat) : BucketWord :=
  ⟨wheelMultiply (ceilWord P c (16000*q)) 128 q,
    wheelMultiply (floorWord P (c-1000) (16000*N)) 128 q,
    wheelMultiply (ceilWord P c (16000*q*q)) 128 (q*q)⟩

theorem source_dens (q N : Nat) (hq : 31≤q) (hq' : q≤1021)
    (hN : 0<N) (hN' : N≤2048) :
    (0<16000*q ∧ 16000*q<2^35) ∧
    (0<16000*N ∧ 16000*N<2^35) ∧
    (0<16000*q*q ∧ 16000*q*q<2^35) := by
  have hh := Nat.mul_le_mul (Nat.mul_le_mul_left 16000 hq') hq'
  refine ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩,⟨Nat.mul_pos (by omega) (by omega),?_⟩⟩
  exact Nat.lt_of_le_of_lt hh (by decide)

/-- Source q1 slope/intercept words: the same unique residue preimage
is used for both, each per-key rounded independently. -/
theorem coarseWord_q1 (P q c N i : Nat)
    (hP : P<2^(128*lanes)) (hi : i<lanes)
    (hw : ∀ j<lanes,digit P 128 j<2^54)
    (hc : c<2^11) (hu : Nat.gcd q W=1)
    (hq : 31≤q) (hq' : q≤1021) (hN : 0<N) (hN' : N≤2048) :
    ∃ r<lanes,(unitAt r*q)%W=unitAt i ∧
      digit (coarseWord P q c N).A1 128 i=
        ceilDiv (digit P 128 r*c) (16000*q) ∧
      digit (coarseWord P q c N).B1 128 i=
        digit P 128 r*(c-1000)/(16000*N) := by
  have hd:=source_dens q N hq hq' hN hN'
  obtain ⟨r,hr,hm,ha⟩:=wheelMultiply_digit (ceilWord P c (16000*q)) 128 q i
    (by decide) hi hu
  obtain ⟨s,hs,hn,hb⟩:=wheelMultiply_digit (floorWord P (c-1000) (16000*N)) 128 q i
    (by decide) hi hu
  have he:=source_unique q i r s hu hr hs hm hn
  rw [←he] at hb
  refine ⟨r,hr,hm,?_,?_⟩
  · change digit (wheelMultiply (ceilWord P c (16000*q)) 128 q) 128 i=_
    rw [ha,ceilWord_digit _ _ _ _ hP hr hw hc hd.1.1 hd.1.2]
  · change digit (wheelMultiply (floorWord P (c-1000) (16000*N)) 128 q) 128 i=_
    rw [hb,floorWord_digit _ _ _ _ hP hr hw (by omega) hd.2.1.1 hd.2.1.2]

/-- Source q^2 linear slope word, at inclusive threshold zero. -/
theorem coarseWord_q2 (P q c N i : Nat)
    (hP : P<2^(128*lanes)) (hi : i<lanes)
    (hw : ∀ j<lanes,digit P 128 j<2^54)
    (hc : c<2^11) (hu : Nat.gcd q W=1)
    (hq : 31≤q) (hq' : q≤1021) (hN : 0<N) (hN' : N≤2048) :
    ∃ r<lanes,(unitAt r*q*q)%W=unitAt i ∧
      digit (coarseWord P q c N).A2 128 i=
        ceilDiv (digit P 128 r*c) (16000*q*q) := by
  have hd:=source_dens q N hq hq' hN hN'
  have hup : Nat.gcd (q*q) W=1 := by
    rw [←Nat.pow_two]
    exact Nat.gcd_pow_left_of_gcd_eq_one hu
  obtain ⟨r,hr,hm,ha⟩:=wheelMultiply_digit (ceilWord P c (16000*q*q)) 128 (q*q) i
    (by decide) hi hup
  refine ⟨r,hr,by simpa [Nat.mul_assoc] using hm,?_⟩
  change digit (wheelMultiply (ceilWord P c (16000*q*q)) 128 (q*q)) 128 i=_
  rw [ha,ceilWord_digit _ _ _ _ hP hr hw hc hd.2.2.1 hd.2.2.2]

/-- For big E, only slot0 needs a mask: every higher quotient slot
v=W*s+r exceeds the largest source cutoff1000. Mask is applied
before per-key source rounding. -/
def bigInput (x : PackedRow) (q s : Nat) : Nat :=
  if s=0 then x.E 0 &&& indexedMask 128 lanes (fun i=>decide (vcut q<unitAt i))
  else x.E s

theorem bigInput_digit (x : PackedRow) (q s i : Nat) (hi : i<lanes) :
    digit (bigInput x q s) 128 i=
      if vcut q<EP273.SlotRouting.decode s i then digit (x.E s) 128 i else 0 := by
  unfold bigInput
  by_cases h : s=0
  · subst s
    rw [if_pos rfl,mask_digit _ _ _ _ _ hi (by decide)]
    unfold EP273.SlotRouting.decode
    simp
  · rw [if_neg h]
    have hc : vcut q≤1000 := by
      unfold vcut
      by_cases hq : q≤109
      · rw [if_pos hq]; decide
      · rw [if_neg hq]
        split <;> decide
    have hm : 15015≤W*s := by
      have hmul:=Nat.mul_le_mul_left W (show 1≤s from by omega)
      simpa [W] using hmul
    have hbig : vcut q<EP273.SlotRouting.decode s i := by
      unfold EP273.SlotRouting.decode
      omega
    rw [if_pos hbig]

/-- Each rounded source coefficient is ≤w for actual source caps and
denominators. Gives simple global 64-bit A/B accumulator bounds. -/
theorem coefficient_le_weight (w c d : Nat) (hd : 0<d) (h : c≤d) :
    ceilDiv (w*c) d≤w ∧ w*c/d≤w := by
  have hh := (EP273.SparseRouteMasks.ceil_le_iff (w*c) d w hd).2 (Nat.mul_le_mul_left w h)
  refine ⟨hh,?_⟩
  exact Nat.le_trans (by unfold ceilDiv; exact Nat.le_add_right _ _) hh

theorem firstLine_cap (q c N w : Nat) (hq : 31≤q) (hc : c≤1350) (hN : 0<N) :
    (firstLine q c N w).sl≤w ∧ (firstLine q c N w).it≤w := by
  exact ⟨(coefficient_le_weight w c (16000*q) (by omega) (by omega)).1,
    (coefficient_le_weight w (c-1000) (16000*N) (by omega) (by omega)).2⟩

theorem secondLine_cap (q c w : Nat) (hq : 31≤q) (hc : c≤1350) :
    (secondLine q c w).sl≤w := by
  have hd : 1350≤16000*q*q := by
    have hh:=Nat.mul_le_mul (Nat.mul_le_mul_left 16000 (show 31≤q from hq)) hq
    exact Nat.le_trans (by decide) hh
  exact (coefficient_le_weight w c (16000*q*q) (by omega) (Nat.le_trans hc hd)).1

#print axioms coarseWord_q1
#print axioms coarseWord_q2
#print axioms bigInput_digit
#print axioms firstLine_cap
#print axioms secondLine_cap
end EP273.External42PackedBuckets
