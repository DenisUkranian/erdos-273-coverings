import External42BucketBatch

/-! Semantic bridge from a checked actual source frame to every
threshold-column coefficient. Frame membership supplies all divisor
count rows, and independent rounding is applied to each D or E key. -/
namespace EP273.External42BucketSource
open EP273.ConditionalHinge
open EP273.PrefixCore
open EP273.PrefixRecurrence
open EP273.PrefixStepReplay
open EP273.External42Steps
open EP273.PrefixAssembly
open EP273.PackedLanes
open EP273.CRTWheelPacked
open EP273.PackedRowTransport
open EP273.PackedLawRow
open EP273.PackedStageAuto
open EP273.PackedStageSound
open EP273.External42MassInvariant
open EP273.External42PackedBridge
open EP273.External42PackedAllStages
open EP273.External42Buckets
open EP273.External42PackedBuckets
open EP273.External42BucketBatch
open EP273.PackedFrameCertificate
set_option autoImplicit false

theorem ns_bounds (N : Nat) (h : N∈ns) : 0<N ∧ N≤2048 :=
  of_decide_eq_true (List.all_eq_true.mp
    (show ns.all (fun n=>decide (0<n ∧ n≤2048))=true from by decide) N h)

theorem actual_bucket_bounds (r : BudgetRow) (hr : r∈EP273.External42Budget.allRows) :
    31≤r.q ∧ r.q≤1021 ∧ 0<r.c ∧ r.c≤1350 ∧ Nat.gcd r.q W=1 :=
  of_decide_eq_true (List.all_eq_true.mp
    (show EP273.External42Budget.allRows.all (fun r=>decide
      (31≤r.q ∧ r.q≤1021 ∧ 0<r.c ∧ r.c≤1350 ∧ Nat.gcd r.q W=1))=true from by decide) r hr)

theorem bigInput_width (x : PackedRow) (q s : Nat) (h : SourceOK x) (hs : s<16) :
    bigInput x q s<2^(128*lanes) := by
  unfold bigInput
  split
  · exact mask_width _ _ _ _ (h.2.1 0 (by decide))
  · exact h.2.1 s hs

theorem bigInput_bound (x : PackedRow) (q s i : Nat) (h : SourceOK x) (hs : s<16) (hi : i<lanes) :
    digit (bigInput x q s) 128 i<2^54 := by
  rw [bigInput_digit x q s i hi]
  split
  · exact Nat.lt_trans (h.2.2.2 s hs i hi) (by decide)
  · decide

theorem frameInputs_OK (p : Nat→PackedRow) (r : BudgetRow)
    (hr : r∈EP273.External42Budget.allRows) (h : ∀ N,SourceOK (p N))
    (big : Bool) : ∀ x∈frameInputs p r.q r.c big,InputOK x := by
  have hb:=actual_bucket_bounds r hr
  intro x hx
  unfold frameInputs at hx
  obtain ⟨N,hN,hx⟩:=List.mem_flatMap.mp hx
  have hn:=ns_bounds N hN
  cases big
  · simp only [Bool.false_eq_true,if_false,List.mem_singleton] at hx
    subst x
    exact ⟨hb.1,hb.2.1,hb.2.2.2.1,hn.1,hn.2,hb.2.2.2.2,
      (h N).1,fun i hi=>Nat.lt_trans ((h N).2.2.1 i hi) (by decide)⟩
  · simp only [if_true] at hx
    obtain ⟨s,hs,he⟩:=List.mem_map.mp hx
    have hl:=List.mem_range.mp hs
    subst x
    exact ⟨hb.1,hb.2.1,hb.2.2.2.1,hn.1,hn.2,hb.2.2.2.2,
      bigInput_width _ _ _ (h N) hl,fun i hi=>bigInput_bound _ _ _ _ (h N) hl hi⟩

/-- Source weights for a single slot, before the independent charge
rounding. Slots are distinct even if they have the same wheel residue. -/
def slotWeight (xs : Sparse) (q N : Nat) (slot : Option Nat) (i : Nat) : Nat :=
  match slot with
  | none=>weight xs (dkey N i)
  | some s=>if vcut q<EP273.SlotRouting.decode s i then weight xs (ekey N s i) else 0

def slotInput (p : Nat→PackedRow) (q c N : Nat) (s : Option Nat) : Input :=
  ⟨q,c,N,match s with | none=>(p N).D | some j=>bigInput (p N) q j⟩

theorem slotInput_digit (p : Nat→PackedRow) (xs : Sparse) (q c N i : Nat)
    (s : Option Nat) (h : PackedRep p xs) (hi : i<lanes)
    (hs : ∀ j,s=some j→j<16) :
    digit (slotInput p q c N s).P 128 i=slotWeight xs q N s i := by
  cases s with
  | none=>exact (h N).2.2.1 i hi
  | some j=>
    unfold slotInput slotWeight
    dsimp only
    rw [bigInput_digit _ _ _ _ hi,(h N).2.2.2 j (hs j rfl) i hi]

/-- For fixed shift unit q, select one canonical residue source.
All lanes and both slope/intercept source terms use this same index. -/
noncomputable def preimage (q i : Nat) (hi : i<lanes) (hu : Nat.gcd q W=1) : Nat :=
  Classical.choose (wheelMultiply_digit 0 128 q i (by decide) hi hu)

theorem preimage_valid (q i : Nat) (hi : i<lanes) (hu : Nat.gcd q W=1) :
    preimage q i hi hu<lanes ∧ (unitAt (preimage q i hi hu)*q)%W=unitAt i := by
  have h:= Classical.choose_spec (wheelMultiply_digit 0 128 q i (by decide) hi hu)
  exact ⟨h.1,h.2.1⟩

theorem square_unit (q : Nat) (hu : Nat.gcd q W=1) : Nat.gcd (q*q) W=1 := by
  rw [←Nat.pow_two]
  exact Nat.gcd_pow_left_of_gcd_eq_one hu

/-- Direct scalar arithmetic of one canonical source row, used to
interpret the packed coefficient algorithm without invoking its
reciprocal multiplication implementation. -/
theorem slotCoeff_exact (p : Nat→PackedRow) (xs : Sparse) (r : BudgetRow)
    (N i : Nat) (s : Option Nat)
    (h : PackedRep p xs) (hOK : InputOK (slotInput p r.q r.c N s))
    (hi : i<lanes) (hs : ∀ j,s=some j→j<16)
    (hu : Nat.gcd r.q W=1) :
    let a:=preimage r.q i hi hu
    let b:=preimage (r.q*r.q) i hi (square_unit r.q hu)
    digit (coeff (slotInput p r.q r.c N s)).A1 128 i=
      (firstLine r.q r.c N (slotWeight xs r.q N s a)).sl ∧
    digit (coeff (slotInput p r.q r.c N s)).B1 128 i=
      (firstLine r.q r.c N (slotWeight xs r.q N s a)).it ∧
    digit (coeff (slotInput p r.q r.c N s)).A2 128 i=
      (secondLine r.q r.c (slotWeight xs r.q N s b)).sl := by
  let x:=slotInput p r.q r.c N s
  change 31≤r.q ∧ r.q≤1021 ∧ r.c≤1350 ∧ 0<N ∧ N≤2048 ∧ Nat.gcd r.q W=1 ∧ x.P<2^(128*lanes) ∧ (∀ i<lanes,digit x.P 128 i<2^54) at hOK
  obtain ⟨hq,hq',hc,hN,hN',hunit,hP,hw⟩:=hOK
  have hqp:=preimage_valid r.q i hi hu
  have hqq:=preimage_valid (r.q*r.q) i hi (square_unit r.q hu)
  obtain ⟨a,ha,ma,h1,h2⟩:=coarseWord_q1 x.P r.q r.c N i hP hi hw
    (by omega) hu hq hq' hN hN'
  obtain ⟨b,hb,mb,h3⟩:=coarseWord_q2 x.P r.q r.c N i hP hi hw
    (by omega) hu hq hq' hN hN'
  have hA:=source_unique r.q i a (preimage r.q i hi hu) hu ha hqp.1 ma hqp.2
  have hB:=source_unique (r.q*r.q) i b (preimage (r.q*r.q) i hi (square_unit r.q hu))
    (square_unit r.q hu) hb hqq.1 (by simpa [Nat.mul_assoc] using mb) hqq.2
  rw [hA] at h1 h2
  rw [hB] at h3
  rw [slotInput_digit p xs _ _ _ _ s h hqp.1 hs] at h1 h2
  rw [slotInput_digit p xs _ _ _ _ s h hqq.1 hs] at h3
  exact ⟨h1,h2,h3⟩

theorem actual_frameInputs_OK (p : Nat→PackedRow) (k : Nat) (r : BudgetRow)
    (hr : r∈EP273.External42Budget.allRows)
    (h : PackedRep p (lawRun frozen31 (EP273.External42Budget.allRows.take k))) (big : Bool) :
    ∀ x∈frameInputs p r.q r.c big,InputOK x :=
  frameInputs_OK p r hr (actual_sourceOK p k h) big

def selectedSlots (big : Bool) : List (Option Nat) :=
  if big then (List.range 16).map some else [none]

theorem slot_bound (big : Bool) (s : Option Nat) (hs : s∈selectedSlots big) :
    ∀ j,s=some j→j<16 := by
  intro j hj
  subst s
  cases big
  · simp [selectedSlots] at hs
  · simpa [selectedSlots] using hs

theorem frameInputs_map (p : Nat→PackedRow) (q c : Nat) (big : Bool) :
    frameInputs p q c big=ns.flatMap (fun n=>
      (selectedSlots big).map (slotInput p q c n)) := by
  cases big <;> simp [frameInputs,selectedSlots,slotInput,List.map_map,Function.comp_def]

theorem slotInput_mem (p : Nat→PackedRow) (q c N : Nat) (big : Bool) (s : Option Nat)
    (hN : N∈ns) (hs : s∈selectedSlots big) :
    slotInput p q c N s∈frameInputs p q c big := by
  rw [frameInputs_map]
  exact List.mem_flatMap.mpr ⟨N,hN,List.mem_map.mpr ⟨s,hs,rfl⟩⟩

/-- The scalar source formulas for a whole selected threshold column.
Only actual per-key weights appear here; both reciprocal multiplication
and packed shifts have been eliminated. -/
def scalarA (xs : Sparse) (q c h a b : Nat) (big : Bool) : Nat :=
  wt ns (fun N=>wt (selectedSlots big) (fun s=>
    (if threshold q c N≤h then (firstLine q c N (slotWeight xs q N s a)).sl else 0)+
    (secondLine q c (slotWeight xs q N s b)).sl))
def scalarB (xs : Sparse) (q c h a : Nat) (big : Bool) : Nat :=
  wt ns (fun N=>wt (selectedSlots big) (fun s=>
    if threshold q c N≤h then (firstLine q c N (slotWeight xs q N s a)).it else 0))

theorem stage_column_source (p : Nat→PackedRow) (xs : Sparse) (r : BudgetRow)
    (big : Bool) (h i A B : Nat) (hi : i<lanes)
    (hr : r∈EP273.External42Budget.allRows)
    (hRep : PackedRep p xs) (hS : ∀ N,SourceOK (p N))
    (hCheck : checkColumn (frameInputs p r.q r.c big) h A B=true) :
    let hu:Nat.gcd r.q W=1 := (actual_bucket_bounds r hr).2.2.2.2
    let a:=preimage r.q i hi hu
    let b:=preimage (r.q*r.q) i hi (square_unit r.q hu)
    digit A 128 i=scalarA xs r.q r.c h a b big ∧
    digit B 128 i=scalarB xs r.q r.c h a big := by
  have hl : (frameInputs p r.q r.c big).length≤1000000 := by
    rw [frameInputs_length]
    split <;> decide
  have hOK:=frameInputs_OK p r hr hS big
  obtain ⟨hA,hB⟩:=checkColumn_sound _ _ _ _ hOK hl hCheck i hi
  let hu:= (actual_bucket_bounds r hr).2.2.2.2
  let a:=preimage r.q i hi hu
  let b:=preimage (r.q*r.q) i hi (square_unit r.q hu)
  change digit A 128 i=scalarA xs r.q r.c h a b big ∧
    digit B 128 i=scalarB xs r.q r.c h a big
  refine ⟨?_,?_⟩
  · rw [hA,frameInputs_map,wt_flatMap]
    unfold scalarA
    apply wt_congr
    intro N hN
    rw [wt_map]
    apply wt_congr
    intro s hs
    have hh:=slotCoeff_exact p xs r N i s hRep
      (hOK _ (slotInput_mem p r.q r.c N big s hN hs)) hi (slot_bound big s hs) hu
    change (if threshold r.q r.c N≤h then digit (coeff (slotInput p r.q r.c N s)).A1 128 i else 0)+
      digit (coeff (slotInput p r.q r.c N s)).A2 128 i=_
    rw [hh.1,hh.2.2]
  · rw [hB,frameInputs_map,wt_flatMap]
    unfold scalarB
    apply wt_congr
    intro N hN
    rw [wt_map]
    apply wt_congr
    intro s hs
    have hh:=slotCoeff_exact p xs r N i s hRep
      (hOK _ (slotInput_mem p r.q r.c N big s hN hs)) hi (slot_bound big s hs) hu
    change (if threshold r.q r.c N≤h then digit (coeff (slotInput p r.q r.c N s)).B1 128 i else 0)=_
    rw [hh.2.1]

/-- No unchecked packed representation premise: verified actual frame
chain suffices for the whole scalar coefficient column. -/
theorem actual_stage_column_source (k : Nat) (frames : List (Nat→PackedRow)) (r : BudgetRow)
    (big : Bool) (h i A B : Nat) (hi : i<lanes)
    (hr : r∈EP273.External42Budget.allRows)
    (hChain : checkChain initialPacked (EP273.External42Budget.allRows.take k) frames=true)
    (hCheck : checkColumn (frameInputs (frame (lastFrame initialPacked frames)) r.q r.c big) h A B=true) :
    let xs:=lawRun frozen31 (EP273.External42Budget.allRows.take k)
    let hu:Nat.gcd r.q W=1 := (actual_bucket_bounds r hr).2.2.2.2
    let a:=preimage r.q i hi hu
    let b:=preimage (r.q*r.q) i hi (square_unit r.q hu)
    digit A 128 i=scalarA xs r.q r.c h a b big ∧
    digit B 128 i=scalarB xs r.q r.c h a big := by
  have hRep:=actual_chain_sound k frames hChain
  exact stage_column_source _ _ r big h i A B hi hr hRep
    (actual_sourceOK _ k hRep) hCheck

#print axioms frameInputs_OK
#print axioms slotInput_digit
#print axioms slotCoeff_exact
#print axioms actual_frameInputs_OK
#print axioms stage_column_source
#print axioms actual_stage_column_source
end EP273.External42BucketSource
