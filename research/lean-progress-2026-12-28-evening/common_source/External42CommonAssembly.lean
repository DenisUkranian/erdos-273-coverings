import External42ExactCuts

/-! Source-level common.cpp evaluate assembly. Counts themselves must
still be certified against the arithmetic grid/gate source, and
coefficient column values must still be computed; this result checks
the exact algebra when such finite certificates are supplied. -/
namespace EP273.External42CommonAssembly
open EP273.ConditionalHinge
open EP273.PrefixCore
open EP273.PrefixAssembly
open EP273.PrefixStepReplay
open EP273.External42Buckets
open EP273.External42BucketSource
open EP273.External42BucketReindex
open EP273.External42ExactCuts
open EP273.External42MassInvariant
open EP273.External42Steps
open EP273.PackedStageSound
set_option autoImplicit false

def atomA (q c h R : Nat) (big : Bool) (x : PriorKey×Nat) : Nat :=
  (if isBigKey q big x.1 ∧ keyValue x.1*q%EP273.CRTWheelPacked.W=R then
      if threshold q c x.1.N≤h then (firstLine q c x.1.N x.2).sl else 0 else 0)+
  (if isBigKey q big x.1 ∧ keyValue x.1*q*q%EP273.CRTWheelPacked.W=R then
    (secondLine q c x.2).sl else 0)
def atomB (q c h R : Nat) (big : Bool) (x : PriorKey×Nat) : Nat :=
  if isBigKey q big x.1 ∧ keyValue x.1*q%EP273.CRTWheelPacked.W=R then
      if threshold q c x.1.N≤h then (firstLine q c x.1.N x.2).it else 0 else 0

theorem atom_active (q c h R : Nat) (big : Bool) (x : PriorKey×Nat)
    (hq : 0<q) (hc : 0<c) (hN : 0<x.1.N) :
    atomB q c h R big x≤h*atomA q c h R big x := by
  unfold atomB atomA
  split
  · split
    · have ha:=firstLine_active q c x.1.N x.2 h hq hc hN (by assumption)
      rw [Nat.mul_add]
      exact Nat.le_trans ha (Nat.le_add_right _ _)
    · exact Nat.zero_le _
  · exact Nat.zero_le _

/-- The aggregate source cumulative line evaluated at height h is
exactly the sum of all independently rounded active atom charges.
The unsigned subtraction is valid, with no cancellation loophole. -/
theorem stage_bucket_value (xs : Sparse) (q c h R : Nat) (big : Bool)
    (hq : 0<q) (hc : 0<c) (hN : ∀ x∈xs,0<x.1.N) :
    h*rawA xs q c h R big-rawB xs q c h R big=
      wt xs (fun x=>h*atomA q c h R big x-atomB q c h R big x) := by
  change h*wt xs (atomA q c h R big)-wt xs (atomB q c h R big)=_
  rw [←wt_mul_left,subtract_sum_eq]
  intro x hx
  exact atom_active _ _ _ _ _ _ hq hc (hN x hx)

theorem stage_bucket_dominates_intercept (xs : Sparse) (q c h R : Nat) (big : Bool)
    (hq : 0<q) (hc : 0<c) (hN : ∀ x∈xs,0<x.1.N) :
    rawB xs q c h R big≤h*rawA xs q c h R big := by
  change wt xs (atomB q c h R big)≤h*wt xs (atomA q c h R big)
  rw [←wt_mul_left]
  exact wt_mono _ _ _ (fun x hx=>atom_active _ _ _ _ _ _ hq hc (hN x hx))

theorem atomA_saturated (q c h R : Nat) (big : Bool) (x : PriorKey×Nat)
    (hk : threshold q c x.1.N<300) :
    atomA q c (min h 299) R big x=atomA q c h R big x := by
  unfold atomA
  have he : threshold q c x.1.N≤min h 299 ↔ threshold q c x.1.N≤h :=
    ⟨fun z=>Nat.le_trans z (Nat.min_le_left _ _),fun z=>Nat.le_min.mpr ⟨z,by omega⟩⟩
  by_cases hz : threshold q c x.1.N≤h
  · rw [if_pos hz,if_pos (he.mpr hz)]
  · rw [if_neg hz,if_neg (fun h=>hz (he.mp h))]

theorem atomB_saturated (q c h R : Nat) (big : Bool) (x : PriorKey×Nat)
    (hk : threshold q c x.1.N<300) :
    atomB q c (min h 299) R big x=atomB q c h R big x := by
  unfold atomB
  have he : threshold q c x.1.N≤min h 299 ↔ threshold q c x.1.N≤h :=
    ⟨fun z=>Nat.le_trans z (Nat.min_le_left _ _),fun z=>Nat.le_min.mpr ⟨z,by omega⟩⟩
  by_cases hz : threshold q c x.1.N≤h
  · rw [if_pos hz,if_pos (he.mpr hz)]
  · rw [if_neg hz,if_neg (fun h=>hz (he.mp h))]

theorem actual_column_saturated (k : Nat) (hk : k<EP273.External42Budget.allRows.length)
    (h R : Nat) (big : Bool) :
    let xs:=lawRun frozen31 (EP273.External42Budget.allRows.take k)
    let r:=EP273.External42Budget.allRows[k]
    rawA xs r.q r.c (min h 299) R big=rawA xs r.q r.c h R big ∧
    rawB xs r.q r.c (min h 299) R big=rawB xs r.q r.c h R big := by
  let xs:=lawRun frozen31 (EP273.External42Budget.allRows.take k)
  let r:=EP273.External42Budget.allRows[k]
  have hr:r∈EP273.External42Budget.allRows:=List.getElem_mem _
  have hs:=actual_law_invariants k
  have hc:0<r.c:=(actual_bucket_bounds r hr).2.2.1
  have ht : ∀ x∈xs,threshold r.q r.c x.1.N<300 := fun x hx=>
    actual_coarse_threshold r _ hr (hs.2.1 x hx).1 hc
  refine ⟨?_,?_⟩
  · change wt xs (atomA r.q r.c (min h 299) R big)=wt xs (atomA r.q r.c h R big)
    exact wt_congr _ _ _ (fun x hx=>atomA_saturated _ _ _ _ _ _ (ht x hx))
  · change wt xs (atomB r.q r.c (min h 299) R big)=wt xs (atomB r.q r.c h R big)
    exact wt_congr _ _ _ (fun x hx=>atomB_saturated _ _ _ _ _ _ (ht x hx))

/-- Coarse D and big-E stage sums can be accumulated over all q
before the source's subtraction; independently rounded active
coefficients are never rounded again on merging stages. -/
theorem grouped_stages (ks : List Nat) (A B : Nat→Nat) (h : Nat)
    (hAB : ∀ k∈ks,B k≤h*A k) :
    h*wt ks A-wt ks B=wt ks (fun k=>h*A k-B k) := by
  rw [←wt_mul_left,subtract_sum_eq]
  exact hAB

/-- Every actual prefix stage defines one pair of source charges. -/
def stageList : List Nat := List.range EP273.External42Budget.allRows.length

def stageA (big : Bool) (h R k : Nat) : Nat :=
  match EP273.External42Budget.allRows[k]? with
  | none=>0
  | some r=>rawA (lawRun frozen31 (EP273.External42Budget.allRows.take k)) r.q r.c h R big
def stageB (big : Bool) (h R k : Nat) : Nat :=
  match EP273.External42Budget.allRows[k]? with
  | none=>0
  | some r=>rawB (lawRun frozen31 (EP273.External42Budget.allRows.take k)) r.q r.c h R big

theorem stageAB (big : Bool) (h R k : Nat) (hk : k∈stageList) :
    stageB big h R k≤h*stageA big h R k := by
  have hK:=List.mem_range.mp hk
  unfold stageA stageB
  rw [List.getElem?_eq_getElem hK]
  dsimp only
  let r:=EP273.External42Budget.allRows[k]
  have hb:=actual_bucket_bounds r (List.getElem_mem _)
  have hv:=actual_law_invariants k
  exact stage_bucket_dominates_intercept _ _ _ _ _ _
    (Nat.lt_of_lt_of_le (by decide:0<31) hb.1) hb.2.2.1 (fun x hx=>(hv.2.1 x hx).1)

/-- Actual total coarse source at one wheel residue, including
optional big-E only on large smooth grid cells. -/
def fullA (large : Bool) (h R : Nat) : Nat :=
  wt stageList (fun k=>stageA false h R k+if large then stageA true h R k else 0)
def fullB (large : Bool) (h R : Nat) : Nat :=
  wt stageList (fun k=>stageB false h R k+if large then stageB true h R k else 0)

theorem full_value (large : Bool) (h R : Nat) :
    h*fullA large h R-fullB large h R=
      wt stageList (fun k=>
        (h*stageA false h R k-stageB false h R k)+
        if large then h*stageA true h R k-stageB true h R k else 0) := by
  unfold fullA fullB
  rw [grouped_stages]
  · apply wt_congr
    intro k hk
    by_cases hL : large=true
    · rw [if_pos hL,if_pos hL,if_pos hL,Nat.mul_add]
      have ha:=stageAB false h R k hk
      have hb:=stageAB true h R k hk
      omega
    · rw [if_neg hL,if_neg hL,if_neg hL]
      simp
  · intro k hk
    by_cases hL : large=true
    · rw [if_pos hL,if_pos hL,Nat.mul_add]
      exact Nat.add_le_add (stageAB false h R k hk) (stageAB true h R k hk)
    · rw [if_neg hL,if_neg hL]
      simpa using stageAB false h R k hk

/-- Original exactOne tasks are invoked on all small cells, or only
when v≤vcut on large smooth cells. Remaining E keys are the
big-E bucket and are not charged twice. -/
def allowedTask (q v : Nat) (large : Bool) : Prop := large=false ∨ v≤vcut q

instance (q v : Nat) (large : Bool) : Decidable (allowedTask q v large) := by
  unfold allowedTask
  infer_instance

def exactV : List Nat := List.range 240001

def rawExactStage (xs : Sparse) (q : Nat) (large : Bool) (c : Nat) (height : Nat→Nat) : Nat :=
  wt xs (fun x=>match x.1.v with
  | .residue _=>0
  | .exact v=>if allowedTask q v large then lineValue (exactLine q c x.1.N x.2) (height v) else 0)

theorem exactTaskEnumeration (xs : Sparse) (q c : Nat) (large : Bool) (height : Nat→Nat)
    (hq : 0<q) (hc : 0<c) (hU : EP273.External42SourceMap.Unique xs)
    (hV : ∀ x∈xs,EP273.External42PackedBridge.KeyValid x.1)
    (hNS : EP273.PackedFrameCertificate.NSupport xs) :
    wt exactV (fun v=>if allowedTask q v large then exactOneValue q c (height v) (taskRows xs v) else 0)=
      rawExactStage xs q large c height := by
  have he : wt exactV (fun v=>if allowedTask q v large then exactOneValue q c (height v) (taskRows xs v) else 0)=
      wt exactV (fun v=>wt xs (fun x=>if allowedTask q v large ∧ x.1.v=.exact v
        then lineValue (exactLine q c x.1.N x.2) (height v) else 0)) := by
    apply wt_congr
    intro v hv
    by_cases h : allowedTask q v large
    · rw [if_pos h,exact_task_raw _ _ _ _ _ hq hc hU hNS]
      apply wt_congr
      intro x hx
      simp [h]
    · rw [if_neg h]
      symm
      apply Eq.trans (b:=wt xs (fun _=>0)) _ (wt_zero _)
      apply wt_congr
      intro x hx
      exact if_neg (fun hh=>h hh.1)
  rw [he,EP273.External42SourceMap.wt_swap]
  unfold rawExactStage
  apply wt_congr
  intro x hx
  cases hv : x.1.v with
  | residue r=>
    apply Eq.trans (b:=wt exactV (fun _=>0)) _ (wt_zero _)
    apply wt_congr
    intro v h
    simp
  | exact v=>
    have hv':v≤240000:=by
      have hh:=(hV x hx).2.2
      rw [hv] at hh
      exact hh.1
    change _=if allowedTask q v large then lineValue (exactLine q c x.1.N x.2) (height v) else 0
    by_cases hL : allowedTask q v large
    · rw [if_pos hL]
      have hq : ∀ t∈exactV,
          (if allowedTask q t large ∧ DivKey.exact v=DivKey.exact t then
            lineValue (exactLine q c x.1.N x.2) (height t) else 0)=
          (if t=v then lineValue (exactLine q c x.1.N x.2) (height v) else 0) := by
        intro t ht
        by_cases h : t=v
        · subst t
          rw [if_pos ⟨hL,rfl⟩,if_pos rfl]
        · rw [if_neg (fun he=>h (DivKey.exact.inj he.2).symm),if_neg h]
      rw [wt_congr _ _ _ hq]
      exact wt_one_key _ _ _ List.nodup_range (List.mem_range.mpr (by omega))
    · rw [if_neg hL]
      apply Eq.trans (b:=wt exactV (fun _=>0)) _ (wt_zero _)
      apply wt_congr
      intro t ht
      exact if_neg (fun he : allowedTask q t large ∧ DivKey.exact v=DivKey.exact t=>hL ((DivKey.exact.inj he.2).symm ▸ he.1))

theorem actual_exactTaskEnumeration (k : Nat) (hk : k<EP273.External42Budget.allRows.length)
    (large : Bool) (height : Nat→Nat) :
    let xs:=lawRun frozen31 (EP273.External42Budget.allRows.take k)
    let r:=EP273.External42Budget.allRows[k]
    wt exactV (fun v=>if allowedTask r.q v large then exactOneValue r.q r.c (height v) (taskRows xs v) else 0)=
      rawExactStage xs r.q large r.c height := by
  let r:=EP273.External42Budget.allRows[k]
  have hb:=actual_bucket_bounds r (List.getElem_mem _)
  have hs:=actual_law_invariants k
  exact exactTaskEnumeration _ _ _ _ _
    (Nat.lt_of_lt_of_le (by decide:0<31) hb.1) hb.2.2.1 hs.1 hs.2.1 hs.2.2

/-- Actual per-cell source arithmetic, leaving gate heights and the
independently certified source missing total explicit. -/
def cellCoarse (large : Bool) (heights : Nat→Nat) : Nat :=
  wt (List.range EP273.CRTWheelPacked.lanes) (fun i=>
    let h:=heights i
    let R:=EP273.CRTWheelPacked.unitAt i
    h*fullA large h R-fullB large h R)

def cellExact (large : Bool) (heights : Nat→Nat→Nat) : Nat :=
  wt stageList (fun k=>match EP273.External42Budget.allRows[k]? with
    | none=>0
    | some r=>rawExactStage (lawRun frozen31 (EP273.External42Budget.allRows.take k))
      r.q large r.c (heights k))

def cellSource (large : Bool) (coarseH : Nat→Nat) (exactH : Nat→Nat→Nat) (missing hmax : Nat) : Nat :=
  cellCoarse large coarseH+cellExact large exactH+hmax*missing

/-- Exact source evaluator interface. A finite cell checker can
provide independently verified totals for the two loops and the
missing ledger. The returned coefficient equals the source value;
no unchecked arithmetic, height or provenance claim is implicit. -/
def checkCell (coarse exact missing hmax reported : Nat) : Bool :=
  decide (coarse+exact+hmax*missing=reported)

theorem checkCell_sound (large : Bool) (coarseH : Nat→Nat) (exactH : Nat→Nat→Nat)
    (coarse exact missing hmax reported : Nat)
    (hC : coarse=cellCoarse large coarseH) (hE : exact=cellExact large exactH)
    (hCheck : checkCell coarse exact missing hmax reported=true) :
    reported=cellSource large coarseH exactH missing hmax := by
  have hh : coarse+exact+hmax*missing=reported:=of_decide_eq_true hCheck
  rw [hC,hE] at hh
  exact hh.symm

#print axioms stage_bucket_value
#print axioms actual_column_saturated
#print axioms full_value
#print axioms actual_exactTaskEnumeration
#print axioms checkCell_sound
end EP273.External42CommonAssembly
