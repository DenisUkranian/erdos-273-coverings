import External42PackedBuckets
import PackedFrameCertificate

/-! Complete packed threshold-array accumulation interface.
Each input is one source q,N histogram (D or one E quotient slot);
floor/ceil already happened independently inside coarseWord.
A1/B1 at source threshold and A2 at zero are aggregated without
any lane carry. -/
namespace EP273.External42BucketBatch
open EP273.ConditionalHinge
open EP273.PrefixCore
open EP273.PrefixAssembly
open EP273.PackedLanes
open EP273.CRTWheelPacked
open EP273.PackedRowTransport
open EP273.PackedLawRow
open EP273.PackedStageBudgets
open EP273.PackedStageWidths
open EP273.PackedStageSound
open EP273.External42CoefficientWord
open EP273.External42Buckets
open EP273.External42PackedBuckets
open EP273.PackedFrameCertificate
set_option autoImplicit false

structure Input where
  q : Nat
  c : Nat
  N : Nat
  P : Nat

def InputOK (x : Input) : Prop :=
  31≤x.q ∧ x.q≤1021 ∧ x.c≤1350 ∧ 0<x.N ∧ x.N≤2048 ∧ Nat.gcd x.q W=1 ∧
  x.P<2^(128*lanes) ∧ ∀ i<lanes,digit x.P 128 i<2^54

theorem floor_word_width (P c d : Nat) : floorWord P c d<2^(128*lanes) := by
  unfold floorWord
  apply Nat.and_lt_two_pow
  apply closedMask_width
  omega

theorem ceil_word_width (P c d : Nat) : ceilWord P c d<2^(128*lanes) := by
  unfold ceilWord
  apply Nat.and_lt_two_pow
  apply closedMask_width
  omega

def coeff (x : Input) : BucketWord := coarseWord x.P x.q x.c x.N

theorem coeff_width (x : Input) :
    (coeff x).A1<2^(128*lanes) ∧ (coeff x).B1<2^(128*lanes) ∧
      (coeff x).A2<2^(128*lanes) := by
  unfold coeff coarseWord
  exact ⟨wheel_width _ _ _ (ceil_word_width _ _ _),
    wheel_width _ _ _ (floor_word_width _ _ _),
    wheel_width _ _ _ (ceil_word_width _ _ _)⟩

theorem coeff_digit_cap (x : Input) (h : InputOK x) (i : Nat) (hi : i<lanes) :
    digit (coeff x).A1 128 i<2^54 ∧
      digit (coeff x).B1 128 i<2^54 ∧ digit (coeff x).A2 128 i<2^54 := by
  obtain ⟨hq,hq',hc,hN,hN',hu,hP,hw⟩:=h
  obtain ⟨r,hr,hm,hA,hB⟩:=coarseWord_q1 x.P x.q x.c x.N i hP hi hw
    (by omega) hu hq hq' hN hN'
  obtain ⟨s,hs,hn,hC⟩:=coarseWord_q2 x.P x.q x.c x.N i hP hi hw
    (by omega) hu hq hq' hN hN'
  have h1:=firstLine_cap x.q x.c x.N (digit x.P 128 r) hq hc hN
  have h2:=secondLine_cap x.q x.c (digit x.P 128 s) hq hc
  change digit (coarseWord x.P x.q x.c x.N).A1 128 i<2^54 ∧
    digit (coarseWord x.P x.q x.c x.N).B1 128 i<2^54 ∧
    digit (coarseWord x.P x.q x.c x.N).A2 128 i<2^54
  rw [hA,hB,hC]
  exact ⟨Nat.lt_of_le_of_lt h1.1 (hw r hr),Nat.lt_of_le_of_lt h1.2 (hw r hr),
    Nat.lt_of_le_of_lt h2 (hw s hs)⟩

/-- Complete prefix column h: q1 terms if threshold≤h, q2 always.
Each physical source atom was rounded once even if words share the
same destination residue. -/
def termsA (xs : List Input) (h : Nat) : List Nat :=
  xs.flatMap (fun x=>if threshold x.q x.c x.N≤h then [(coeff x).A1,(coeff x).A2]
    else [(coeff x).A2])

def termsB (xs : List Input) (h : Nat) : List Nat :=
  xs.flatMap (fun x=>if threshold x.q x.c x.N≤h then [(coeff x).B1] else [])

def wordA (xs : List Input) (h : Nat) : Nat := wt (termsA xs h) id
def wordB (xs : List Input) (h : Nat) : Nat := wt (termsB xs h) id

theorem termsA_length (xs : List Input) (h : Nat) : (termsA xs h).length≤2*xs.length := by
  induction xs with
  | nil=>simp [termsA]
  | cons x xs ih=>
    unfold termsA
    rw [List.flatMap_cons,List.length_append]
    change (if threshold x.q x.c x.N≤h then [(coeff x).A1,(coeff x).A2] else [(coeff x).A2]).length+
      (termsA xs h).length≤2*(xs.length+1)
    split <;> simp only [List.length_cons,List.length_nil] <;> omega

theorem termsB_length (xs : List Input) (h : Nat) : (termsB xs h).length≤xs.length := by
  induction xs with
  | nil=>simp [termsB]
  | cons x xs ih=>
    unfold termsB
    rw [List.flatMap_cons,List.length_append]
    change (if threshold x.q x.c x.N≤h then [(coeff x).B1] else []).length+
      (termsB xs h).length≤xs.length+1
    split <;> simp only [List.length_cons,List.length_nil] <;> omega

theorem termsA_member (xs : List Input) (h P : Nat) (hp : P∈termsA xs h) :
    ∃ x∈xs,P=(coeff x).A1∨P=(coeff x).A2 := by
  unfold termsA at hp
  obtain ⟨x,hx,hh⟩:=List.mem_flatMap.mp hp
  refine ⟨x,hx,?_⟩
  by_cases h : threshold x.q x.c x.N≤h
  · simp only [if_pos h,List.mem_cons,List.not_mem_nil,or_false] at hh
    exact hh
  · simp only [if_neg h,List.mem_singleton] at hh
    exact Or.inr hh

theorem termsB_member (xs : List Input) (h P : Nat) (hp : P∈termsB xs h) :
    ∃ x∈xs,P=(coeff x).B1 := by
  unfold termsB at hp
  obtain ⟨x,hx,hh⟩:=List.mem_flatMap.mp hp
  refine ⟨x,hx,?_⟩
  by_cases h : threshold x.q x.c x.N≤h
  · simpa [h] using hh
  · simp [h] at hh

theorem termsA_bounds (xs : List Input) (h : Nat) (hOK : ∀ x∈xs,InputOK x) :
    ∀ P∈termsA xs h,P<2^(128*lanes) ∧ ∀ i<lanes,digit P 128 i≤2^54 := by
  intro P hp
  obtain ⟨x,hx,hp⟩:=termsA_member xs h P hp
  rcases hp with hp|hp
  · rw [hp]
    exact ⟨(coeff_width x).1,fun i hi=>Nat.le_of_lt (coeff_digit_cap x (hOK x hx) i hi).1⟩
  · rw [hp]
    exact ⟨(coeff_width x).2.2,fun i hi=>Nat.le_of_lt (coeff_digit_cap x (hOK x hx) i hi).2.2⟩

theorem termsB_bounds (xs : List Input) (h : Nat) (hOK : ∀ x∈xs,InputOK x) :
    ∀ P∈termsB xs h,P<2^(128*lanes) ∧ ∀ i<lanes,digit P 128 i≤2^54 := by
  intro P hp
  obtain ⟨x,hx,hp⟩:=termsB_member xs h P hp
  rw [hp]
  exact ⟨(coeff_width x).2.1,fun i hi=>Nat.le_of_lt (coeff_digit_cap x (hOK x hx) i hi).2.1⟩

theorem list_no_carry (Ps : List Nat) (hlen : Ps.length≤2000000)
    (hm : ∀ P∈Ps,∀ i<lanes,digit P 128 i≤2^54) :
    ∀ i<lanes,wt Ps (fun P=>digit P 128 i)<2^128 := by
  intro i hi
  have hh:=wt_length_bound Ps (fun P=>digit P 128 i) (2^54) (fun P hp=>hm P hp i hi)
  have hm:=Nat.mul_le_mul_right (2^54) hlen
  exact Nat.lt_of_le_of_lt (Nat.le_trans hh hm) (by decide)

theorem wordA_digit (xs : List Input) (h i : Nat) (hi : i<lanes)
    (hOK : ∀ x∈xs,InputOK x) (hlen : xs.length≤1000000) :
    digit (wordA xs h) 128 i=
      wt xs (fun x=>
        (if threshold x.q x.c x.N≤h then digit (coeff x).A1 128 i else 0)+
        digit (coeff x).A2 128 i) := by
  have hl:=termsA_length xs h
  have hb:=termsA_bounds xs h hOK
  unfold wordA
  change digit (wt (termsA xs h) (fun P=>P)) 128 i=_
  rw [digit_sum_exact _ _ lanes _ (by decide) (fun P hp=>(hb P hp).1)
    (list_no_carry _ (by omega) (fun P hp=>(hb P hp).2)) hi]
  unfold termsA
  rw [wt_flatMap]
  apply wt_congr
  intro x hx
  by_cases h : threshold x.q x.c x.N≤h <;> simp [h,wt]

theorem wordB_digit (xs : List Input) (h i : Nat) (hi : i<lanes)
    (hOK : ∀ x∈xs,InputOK x) (hlen : xs.length≤1000000) :
    digit (wordB xs h) 128 i=
      wt xs (fun x=>if threshold x.q x.c x.N≤h then digit (coeff x).B1 128 i else 0) := by
  have hl:=termsB_length xs h
  have hb:=termsB_bounds xs h hOK
  unfold wordB
  change digit (wt (termsB xs h) (fun P=>P)) 128 i=_
  rw [digit_sum_exact _ _ lanes _ (by decide) (fun P hp=>(hb P hp).1)
    (list_no_carry _ (by omega) (fun P hp=>(hb P hp).2)) hi]
  unfold termsB
  rw [wt_flatMap]
  apply wt_congr
  intro x hx
  by_cases h : threshold x.q x.c x.N≤h <;> simp [h,wt]

/-- Actual frame source rows: one D and, optionally, sixteen E
slots (big cutoff masked), for each of the 48 proved possible N. -/
def frameInputs (p : Nat→PackedRow) (q c : Nat) (big : Bool) : List Input :=
  ns.flatMap (fun n=> if big then
    (List.range 16).map (fun s=>⟨q,c,n,bigInput (p n) q s⟩) else
    [⟨q,c,n,(p n).D⟩])

theorem frameInputs_length (p : Nat→PackedRow) (q c : Nat) (big : Bool) :
    (frameInputs p q c big).length=if big then 768 else 48 := by
  cases big
  · unfold frameInputs
    simp
    decide
  · unfold frameInputs
    simp
    decide

def checkColumn (xs : List Input) (h A B : Nat) : Bool :=
  decide (wordA xs h=A ∧ wordB xs h=B)

/-- A checker result certifies every residue lane of its supplied
A/B column; it does not rely on a hash or selected residue sampling. -/
theorem checkColumn_sound (xs : List Input) (h A B : Nat)
    (hOK : ∀ x∈xs,InputOK x) (hlen : xs.length≤1000000)
    (hc : checkColumn xs h A B=true) :
    ∀ i<lanes,
      digit A 128 i=wt xs (fun x=>
        (if threshold x.q x.c x.N≤h then digit (coeff x).A1 128 i else 0)+
        digit (coeff x).A2 128 i) ∧
      digit B 128 i=wt xs (fun x=>if threshold x.q x.c x.N≤h then digit (coeff x).B1 128 i else 0) := by
  have hh : wordA xs h=A ∧ wordB xs h=B := of_decide_eq_true hc
  intro i hi
  rw [←hh.1,←hh.2]
  exact ⟨wordA_digit xs h i hi hOK hlen,wordB_digit xs h i hi hOK hlen⟩

#print axioms wordA_digit
#print axioms wordB_digit
#print axioms frameInputs_length
#print axioms checkColumn_sound
end EP273.External42BucketBatch
