import External42BucketSource

/-! Reindex the entire source-frame scalar bucket expression to the
original sparse key list. Every valid exact source big key is counted
once, every D key once, and omitted / exact-task keys are not counted. -/
namespace EP273.External42BucketReindex
open EP273.ConditionalHinge
open EP273.PrefixCore
open EP273.PrefixRecurrence
open EP273.PrefixStepReplay
open EP273.PrefixAssembly
open EP273.PackedLanes
open EP273.CRTWheelPacked
open EP273.SlotRouting
open EP273.PackedStageSound
open EP273.External42SourceMap
open EP273.External42ReindexD
open EP273.External42PackedBridge
open EP273.PackedFrameCertificate
open EP273.External42Buckets
open EP273.External42BucketSource
open EP273.External42MassInvariant
open EP273.External42Steps
open EP273.External42PackedAllStages
open EP273.External42BucketBatch
open EP273.PackedRowTransport
open EP273.PrefixGate
open EP273.PackedLawRow
set_option autoImplicit false

def keyValue (k : PriorKey) : Nat :=
  match k.v with | .exact v=>v | .residue r=>r

def isBigKey (q : Nat) (big : Bool) (k : PriorKey) : Prop :=
  match k.v with
  | .exact v=>big=true ∧ vcut q<v
  | .residue _=>big=false

instance (q : Nat) (big : Bool) (k : PriorKey) : Decidable (isBigKey q big k) := by
  unfold isBigKey
  split <;> infer_instance

def keyRoster (q N r : Nat) (big : Bool) : List PriorKey :=
  if big then
    ((List.range 16).filter (fun s=>decide (vcut q<decode s r))).map (fun s=>ekey N s r)
  else [dkey N r]

theorem roster_unique (q N r : Nat) (big : Bool) : (keyRoster q N r big).Nodup := by
  cases big
  · simp [keyRoster]
  · unfold keyRoster
    rw [if_pos rfl]
    exact nodup_map_inj _ _ (List.Nodup.sublist List.filter_sublist List.nodup_range)
      (fun x y=>ekey_slot_inj N r x y)

theorem decode_modulo (s r : Nat) : decode s r%W=unitAt r := by
  unfold decode
  rw [Nat.add_mod]
  simp [Nat.mod_eq_of_lt (show unitAt r<W from Nat.mod_lt _ (by decide))]

theorem roster_mem (k : PriorKey) (q N r : Nat) (big : Bool)
    (hv : KeyValid k) (hr : r<lanes) :
    k∈keyRoster q N r big ↔ k.N=N ∧ isBigKey q big k ∧ keyValue k%W=unitAt r := by
  cases k with
  | mk n v=>
    cases v with
    | exact v=>
      have hvalid : v≤240000 ∧ Nat.gcd v W=1:=hv.2.2
      cases big
      · simp [keyRoster,isBigKey,keyValue,dkey]
      · unfold keyRoster
        rw [if_pos rfl]
        change (⟨n,DivKey.exact v⟩ : PriorKey)∈ ((List.range 16).filter (fun s=>decide (vcut q<decode s r))).map (fun s=>ekey N s r) ↔ n=N ∧ (true=true ∧ vcut q<v) ∧ v%W=unitAt r
        constructor
        · intro h
          obtain ⟨s,hs,he⟩:=List.mem_map.mp h
          have hh:=List.mem_filter.mp hs
          have hv' : decode s r=v:=DivKey.exact.inj (congrArg PriorKey.v he)
          exact ⟨(congrArg PriorKey.N he).symm,⟨rfl,by rw [←hv']; exact of_decide_eq_true hh.2⟩,by rw [←hv',decode_modulo]⟩
        · intro h
          obtain ⟨hn,⟨_,hq⟩,hm⟩:=h
          subst n
          have he:=valid_ekey_decode N v hvalid
          have hl : lane v=r := by
            unfold lane
            rw [hm,index_unitAt _ hr]
          refine List.mem_map.mpr ⟨slot v,List.mem_filter.mpr ⟨List.mem_range.mpr he.1,?_⟩,?_⟩
          · apply decide_eq_true
            rw [←hl,(decode_exact v hvalid.2).2]
            exact hq
          · rw [←hl]
            exact he.2.2
    | residue v=>
      have hv' : v<W ∧ Nat.gcd v W=1:=hv.2.2
      cases big
      · simp only [keyRoster,Bool.false_eq_true,if_false,List.mem_singleton,isBigKey,keyValue]
        rw [Nat.mod_eq_of_lt hv'.1]
        constructor
        · intro h
          exact ⟨(congrArg PriorKey.N h),trivial,DivKey.residue.inj (congrArg PriorKey.v h)⟩
        · intro h
          obtain ⟨hn,_,hm⟩:=h
          subst n
          rw [hm]
          rfl
      · unfold keyRoster
        rw [if_pos rfl]
        constructor
        · intro h
          obtain ⟨s,hs,he⟩:=List.mem_map.mp h
          cases congrArg PriorKey.v he
        · intro h
          exact False.elim (Bool.noConfusion h.2.1)

theorem roster_weight (xs : Sparse) (q N r : Nat) (big : Bool) (f : Nat→Nat) (h0 : f 0=0) :
    wt (selectedSlots big) (fun s=>f (slotWeight xs q N s r))=
      wt (keyRoster q N r big) (fun k=>f (weight xs k)) := by
  cases big
  · rfl
  · unfold selectedSlots keyRoster
    rw [if_pos rfl,if_pos rfl,wt_map,wt_map]
    let F:=fun (s : Nat)=>f (weight xs (ekey N s r))
    change wt (List.range 16) (fun s=>f (if vcut q<decode s r then weight xs (ekey N s r) else 0))=
      wt ((List.range 16).filter (fun s=>decide (vcut q<decode s r))) F
    generalize List.range 16=ss
    induction ss with
    | nil=>rfl
    | cons s ss ih=>
      by_cases he : vcut q<decode s r <;> simp [List.filter_cons,he,wt,h0,ih,F]

/-- This is the exact original sparse loop for one source N and
one residue shift, including the independently rounded source weights. -/
theorem roster_reindex (xs : Sparse) (q N r : Nat) (big : Bool) (f : Nat→Nat)
    (h0 : f 0=0) (hU : Unique xs) (hV : ∀ x∈xs,KeyValid x.1) (hr : r<lanes) :
    wt (selectedSlots big) (fun s=>f (slotWeight xs q N s r))=
      wt xs (fun x=>if x.1.N=N ∧ isBigKey q big x.1 ∧ keyValue x.1%W=unitAt r
        then f x.2 else 0) := by
  rw [roster_weight _ _ _ _ _ _ h0]
  let ks:=keyRoster q N r big
  change wt ks (fun k=>f (weight xs k))=_
  have he : wt ks (fun k=>f (weight xs k))=
      wt ks (fun k=>wt xs (fun x=>if x.1=k then f x.2 else 0)) := by
    apply wt_congr
    intro k hk
    exact (unique_round_lookup xs k f hU h0).symm
  rw [he,wt_swap]
  apply wt_congr
  intro x hx
  rw [candidate_indicator ks x.1 _ (roster_unique _ _ _ _)]
  change (if x.1∈ks then f x.2 else 0)=_
  have hm:=roster_mem x.1 q N r big (hV x hx) hr
  change x.1∈ks ↔ _ at hm
  by_cases hh : x.1∈ks
  · rw [if_pos hh,if_pos (hm.mp hh)]
  · rw [if_neg hh,if_neg (fun h=>hh (hm.mpr h))]

/-- End-to-end raw sparse coefficient sum over all admissible N.
The source's nonzero support is completely covered by ns. -/
theorem allN_reindex (xs : Sparse) (q r : Nat) (big : Bool)
    (f : Nat→Nat→Nat) (h0 : ∀ n,f n 0=0)
    (hU : Unique xs) (hV : ∀ x∈xs,KeyValid x.1) (hNS : NSupport xs) (hr : r<lanes) :
    wt ns (fun N=>wt (selectedSlots big) (fun s=>f N (slotWeight xs q N s r)))=
      wt xs (fun x=>if isBigKey q big x.1 ∧ keyValue x.1%W=unitAt r then f x.1.N x.2 else 0) := by
  have he : wt ns (fun N=>wt (selectedSlots big) (fun s=>f N (slotWeight xs q N s r)))=
      wt ns (fun N=>wt xs (fun x=>if x.1.N=N ∧ isBigKey q big x.1 ∧ keyValue x.1%W=unitAt r
        then f N x.2 else 0)) := by
    apply wt_congr
    intro N hN
    exact roster_reindex _ _ _ _ _ _ (h0 N) hU hV hr
  rw [he,wt_swap]
  apply wt_congr
  intro x hx
  by_cases hb : isBigKey q big x.1 ∧ keyValue x.1%W=unitAt r
  · rw [if_pos hb]
    have he : ∀ N∈ns,
        (if x.1.N=N ∧ isBigKey q big x.1 ∧ keyValue x.1%W=unitAt r then f N x.2 else 0)=
        (if N=x.1.N then f x.1.N x.2 else 0) := by
      intro N hN
      by_cases h : N=x.1.N
      · subst N
        rw [if_pos ⟨rfl,hb⟩,if_pos rfl]
      · rw [if_neg (fun h' : x.1.N=N ∧ _=>h h'.1.symm),if_neg h]
    rw [wt_congr _ _ _ he]
    exact wt_one_key _ _ _ ns_nodup (hNS x hx)
  · rw [if_neg hb]
    apply Eq.trans (b:=wt ns (fun _=>0)) _ (wt_zero _)
    apply wt_congr
    intro N hN
    exact if_neg (fun he : x.1.N=N ∧ _=>hb he.2)


theorem source_law_invariants (xs : Sparse) (rs : List BudgetRow)
    (hU : Unique xs) (hV : ∀ x∈xs,KeyValid x.1) (hNS : NSupport xs)
    (hr : ∀ r∈rs,Nat.gcd r.q W=1) :
    Unique (lawRun xs rs) ∧ (∀ x∈lawRun xs rs,KeyValid x.1) ∧ NSupport (lawRun xs rs) := by
  induction rs generalizing xs with
  | nil=>exact ⟨hU,hV,hNS⟩
  | cons r rs ih=>
    unfold lawRun
    rw [List.foldl_cons]
    apply ih
    · exact extStep_unique _ _ _ _ _ _ _ _
    · exact extStep_valid xs r.q r.c (hr r (by simp)) hV
    · exact step_nsupport xs r.q r.c hNS
    · exact fun z hz=>hr z (by simp [hz])

theorem actual_law_invariants (k : Nat) :
    let xs:=lawRun frozen31 (EP273.External42Budget.allRows.take k)
    Unique xs ∧ (∀ x∈xs,KeyValid x.1) ∧ NSupport xs :=
  source_law_invariants _ _ initialUnique initialValid initialNSupport
    (fun r hr=>(actual_goodcap r (List.mem_of_mem_take hr)).2.1)

/-- The source's original residue shift equals the inverse-wheel
coordinate criterion, even for exact keys exceeding W. -/
theorem shift_iff (v q i a : Nat) (hu : Nat.gcd q W=1)
    (ha : (unitAt a*q)%W=unitAt i) :
    v%W=unitAt a ↔ v*q%W=unitAt i := by
  have hh : (v%W*q)%W=v*q%W:=by
    exact Nat.mod_mul_mod v q W
  constructor
  · intro h
    rw [←hh,h,ha]
  · intro h
    apply mod_mul_cancel_small W (v%W) (unitAt a) q
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    · rw [Nat.gcd_comm]
      exact hu
    · rw [hh,h,ha]

def rawA (xs : Sparse) (q c h R : Nat) (big : Bool) : Nat :=
  wt xs (fun x=>
    (if isBigKey q big x.1 ∧ keyValue x.1*q%W=R then
      if threshold q c x.1.N≤h then (firstLine q c x.1.N x.2).sl else 0 else 0)+
    (if isBigKey q big x.1 ∧ keyValue x.1*q*q%W=R then
      (secondLine q c x.2).sl else 0))

def rawB (xs : Sparse) (q c h R : Nat) (big : Bool) : Nat :=
  wt xs (fun x=>if isBigKey q big x.1 ∧ keyValue x.1*q%W=R then
    if threshold q c x.1.N≤h then (firstLine q c x.1.N x.2).it else 0 else 0)

theorem scalarA_raw (xs : Sparse) (q c h i a b : Nat) (big : Bool)
    (hU : Unique xs) (hV : ∀ x∈xs,KeyValid x.1) (hS : NSupport xs)
    (ha : a<lanes) (hb : b<lanes) (hu : Nat.gcd q W=1)
    (ma : unitAt a*q%W=unitAt i) (mb : unitAt b*(q*q)%W=unitAt i) :
    scalarA xs q c h a b big=rawA xs q c h (unitAt i) big := by
  unfold scalarA rawA
  simp only [wt_add]
  rw [allN_reindex xs q a big (fun N w=>if threshold q c N≤h then (firstLine q c N w).sl else 0)
      (fun n=>by simp [firstLine,ceilDiv]) hU hV hS ha,
    allN_reindex xs q b big (fun _ w=>(secondLine q c w).sl)
      (fun _=>by simp [secondLine,ceilDiv]) hU hV hS hb]
  congr 1
  · apply wt_congr
    intro x hx
    have he : (isBigKey q big x.1 ∧ keyValue x.1%W=unitAt a) ↔
      (isBigKey q big x.1 ∧ keyValue x.1*q%W=unitAt i) :=
      and_congr_right (fun _=>shift_iff _ _ _ _ hu ma)
    by_cases hz : isBigKey q big x.1 ∧ keyValue x.1%W=unitAt a
    · rw [if_pos hz,if_pos (he.mp hz)]
    · rw [if_neg hz,if_neg (fun hh=>hz (he.mpr hh))]
  · apply wt_congr
    intro x hx
    have he : (isBigKey q big x.1 ∧ keyValue x.1%W=unitAt b) ↔
      (isBigKey q big x.1 ∧ keyValue x.1*q*q%W=unitAt i) :=
      and_congr_right (fun _=>by
        rw [Nat.mul_assoc]
        exact shift_iff _ _ _ _ (square_unit q hu) mb)
    by_cases hz : isBigKey q big x.1 ∧ keyValue x.1%W=unitAt b
    · rw [if_pos hz,if_pos (he.mp hz)]
    · rw [if_neg hz,if_neg (fun hh=>hz (he.mpr hh))]

theorem scalarB_raw (xs : Sparse) (q c h i a : Nat) (big : Bool)
    (hU : Unique xs) (hV : ∀ x∈xs,KeyValid x.1) (hS : NSupport xs)
    (ha : a<lanes) (hu : Nat.gcd q W=1) (ma : unitAt a*q%W=unitAt i) :
    scalarB xs q c h a big=rawB xs q c h (unitAt i) big := by
  unfold scalarB rawB
  rw [allN_reindex xs q a big (fun N w=>if threshold q c N≤h then (firstLine q c N w).it else 0)
      (fun n=>by simp [firstLine]) hU hV hS ha]
  apply wt_congr
  intro x hx
  have he : (isBigKey q big x.1 ∧ keyValue x.1%W=unitAt a) ↔
    (isBigKey q big x.1 ∧ keyValue x.1*q%W=unitAt i) :=
    and_congr_right (fun _=>shift_iff _ _ _ _ hu ma)
  by_cases hz : isBigKey q big x.1 ∧ keyValue x.1%W=unitAt a
  · rw [if_pos hz,if_pos (he.mp hz)]
  · rw [if_neg hz,if_neg (fun hh=>hz (he.mpr hh))]

/-- Checked actual frame chain plus a checked column proves the exact
source sparse loop totals for the kth *actual* schedule row. No
unverified source map, mass, coefficient, or key-roster premise. -/
theorem actual_raw_column (k : Nat) (hK : k<EP273.External42Budget.allRows.length)
    (frames : List (Nat→PackedRow)) (big : Bool) (h i A B : Nat) (hi : i<lanes)
    (hChain : checkChain initialPacked (EP273.External42Budget.allRows.take k) frames=true)
    (hCheck : checkColumn (frameInputs (frame (lastFrame initialPacked frames))
      EP273.External42Budget.allRows[k].q EP273.External42Budget.allRows[k].c big) h A B=true) :
    let xs:=lawRun frozen31 (EP273.External42Budget.allRows.take k)
    let r:=EP273.External42Budget.allRows[k]
    digit A 128 i=rawA xs r.q r.c h (unitAt i) big ∧
    digit B 128 i=rawB xs r.q r.c h (unitAt i) big := by
  let r:=EP273.External42Budget.allRows[k]
  have hr:r∈EP273.External42Budget.allRows:=List.getElem_mem _
  have hc:=actual_stage_column_source k frames r big h i A B hi hr hChain hCheck
  have hu:Nat.gcd r.q W=1:=(actual_bucket_bounds r hr).2.2.2.2
  let a:=preimage r.q i hi hu
  let b:=preimage (r.q*r.q) i hi (square_unit r.q hu)
  have ha:=preimage_valid r.q i hi hu
  have hb:=preimage_valid (r.q*r.q) i hi (square_unit r.q hu)
  obtain ⟨hU,hV,hS⟩:=actual_law_invariants k
  exact ⟨hc.1.trans (scalarA_raw _ _ _ _ _ a b big hU hV hS ha.1 hb.1 hu ha.2 hb.2),
    hc.2.trans (scalarB_raw _ _ _ _ _ a big hU hV hS ha.1 hu ha.2)⟩

#print axioms roster_reindex
#print axioms allN_reindex
#print axioms actual_law_invariants
#print axioms scalarA_raw
#print axioms scalarB_raw
#print axioms actual_raw_column
end EP273.External42BucketReindex
