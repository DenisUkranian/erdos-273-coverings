import Source227WitnessEndpoint
namespace EP273.StrongSourceBridge
open EP273.Source227Backward EP273.Source227IntegerCap EP273.Source227Realization
open EP273.Source227Chain EP273.Source227RootJoin EP273.Source227RosterProjection
open EP273.Source227RosterChain EP273.Source227PrimeModel EP273.Source227Assembly
open EP273.VirtualRectangle EP273.RectangleIntegral EP273.Source227RootCap EP273.Reduction
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable def queryLabel (B m r : Nat) : Label Atom A :=
  ⟨rootPred (rootRaw B m r), blocks.reverse.map (fun b => blockToken b B m r)⟩
theorem guard_single (f : Frame A) (g : Token A) (z : A) :
    decide (active f.P f.Q g z=1) = query f g z := by
  unfold query active
  simp
theorem guard_blocks (B m r x : Nat) (bs : List Block) (zs : List A)
    (h : blockRealizes B x bs zs) :
    guardOK (bs.map (fun b => primeFrame b.p b.q)) zs
      (bs.map (fun b => blockToken b B m r)) = true ↔
      ∀ d∈blockModuli B bs, x%(m.gcd d)=r%(m.gcd d) := by
  induction bs generalizing zs with
  | nil =>
    cases zs with
    | nil => simp [guardOK,blockModuli]
    | cons z zs => simp [blockRealizes] at h
  | cons b bs ih =>
    cases zs with
    | nil => simp [blockRealizes] at h
    | cons z zs =>
      simp only [blockRealizes] at h
      obtain ⟨hz1,hz2,ht⟩:=h
      simp only [List.map_cons,guardOK,Bool.and_eq_true]
      rw [guard_single,ih zs ht]
      change query (blockModel B b).frame (blockToken b B m r) z = true ∧ _ ↔ _
      rw [block_query_iff b B m r x z ⟨hz1,hz2⟩]
      simp [blockModuli,List.mem_cons,List.mem_append]
      rw [and_assoc]
theorem frames_reverse (fs : List (Frame A)) (cs : List (Couple Atom A)) :
    frames fs cs = (cs.map (fun c => c.model.frame)).reverse ++ fs := by
  induction cs generalizing fs with
  | nil => rfl
  | cons c cs ih =>
    simp only [frames,List.map_cons,List.reverse_cons]
    rw [ih]
    simp
theorem frames_actual (B : Nat) (cs : List (Couple Atom A))
    (hm : cs.map Couple.model = blocks.map (blockModel B)) :
    frames [] cs = blocks.reverse.map (fun b=>primeFrame b.p b.q) := by
  rw [frames_reverse]
  simp only [List.append_nil]
  have h := congrArg (fun xs : List (Model A) => xs.map Model.frame) hm
  simp only [List.map_map,Function.comp_def] at h
  rw [h]
  simp only [List.map_reverse]
  rfl
theorem label_actual (B m r x:Nat) (cs : List (Couple Atom A))
    (hm : cs.map Couple.model=blocks.map (blockModel B))
    (h:Hist Atom A) (hreal:wholeRealizes B x blocks h)
    (hmpos:0<m) (hdiv:m∣fullPeriod B):
    labelOK (frames [] cs) h (queryLabel B m r)=true ↔ x%m=r%m := by
  rw [frames_actual B cs hm]
  unfold labelOK queryLabel
  rw [Bool.and_eq_true,root_hit_iff B m r x h.1 hreal.1,guard_blocks B m r x blocks.reverse h.2 hreal.2]
  rw [gcd_mod_iff m r x (allModuli B) hmpos (allModuli_coprime B) hdiv]
  constructor
  · rintro ⟨⟨h2,h3,h5,h7⟩,hrest⟩ d hd
    simp only [allModuli,List.mem_append] at hd
    rcases hd with hroot | hb
    · simp at hroot
      rcases hroot with rfl|rfl|rfl|rfl <;> assumption
    · apply hrest
      exact (mem_blockModuli_reverse B blocks d).mpr hb
  · intro ht
    exact ⟨⟨ht _ (by simp [allModuli]),ht _ (by simp [allModuli]),
      ht _ (by simp [allModuli]),ht _ (by simp [allModuli])⟩,
      fun d hd=>ht d (List.mem_append.mpr (Or.inr ((mem_blockModuli_reverse B blocks d).mp hd)))⟩
structure WeightedQuery where
  m : Nat
  r : Nat
  w : Nat
def valid (B : Nat) (q : WeightedQuery) : Prop := 0<q.m ∧ q.m∣fullPeriod B
noncomputable def weightedExpr (B : Nat) : List WeightedQuery → E Atom A
  | [] => .labels []
  | q::qs => .add (.scale q.w (.labels [queryLabel B q.m q.r])) (weightedExpr B qs)
def weightedHits (x : Nat) : List WeightedQuery → Nat
  | [] => 0
  | q::qs => (if x%q.m=q.r%q.m then q.w else 0) + weightedHits x qs
theorem expr_actual (B x : Nat) (cs : List (Couple Atom A))
    (hm : cs.map Couple.model=blocks.map (blockModel B))
    (h:Hist Atom A) (hreal:wholeRealizes B x blocks h)
    (qs : List WeightedQuery) (hv : ∀ q∈qs,valid B q):
    evalE (frames [] cs) h (weightedExpr B qs) = weightedHits x qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    have hq:=hv q (by simp)
    have hrest:=ih (fun q hq=>hv q (by simp [hq]))
    have hl:=label_actual B q.m q.r x cs hm h hreal hq.1 hq.2
    by_cases hh:x%q.m=q.r%q.m
    · have hyes:=hl.mpr hh
      simp [weightedExpr,weightedHits,evalE,sumN,hrest,hh,hyes]
    · have hno:labelOK (frames [] cs) h (queryLabel B q.m q.r)=false := by
        cases hz:labelOK (frames [] cs) h (queryLabel B q.m q.r) <;> simp_all
      simp [weightedExpr,weightedHits,evalE,sumN,hrest,hh,hno]
theorem depth_actual (B : Nat) (cs : List (Couple Atom A))
    (hm : cs.map Couple.model=blocks.map (blockModel B))
    (c:Couple Atom A) (hc:c∈cs) : c.model.depth=B+1 := by
  have hh:c.model∈cs.map Couple.model:=List.mem_map.mpr ⟨c,hc,rfl⟩
  rw [hm] at hh
  obtain ⟨b,hb,he⟩:=List.mem_map.mp hh
  rw [←he]
  rfl
theorem weighted_finite (B : Nat) (qs : List WeightedQuery):
    finiteE (B+1) (weightedExpr B qs) := by
  induction qs with
  | nil => simp [weightedExpr,finiteE]
  | cons q qs ih =>
    simp only [weightedExpr,finiteE]
    refine ⟨?_,ih⟩
    intro l hl g hg
    simp only [List.mem_singleton] at hl
    subst l
    unfold queryLabel at hg
    obtain ⟨b,hb,rfl⟩:=List.mem_map.mp hg
    exact ⟨Nat.lt_succ_of_le (ex_bound b.p B q.m (Or.inr b.hp)),Nat.lt_succ_of_le (ex_bound b.q B q.m b.hq)⟩
def hingeMass (μ:EP273.Source227OrbitMeasure.Measure) (qs:List WeightedQuery) (t:Nat):Nat :=
  (μ.map (fun z=> z.2 * (weightedHits z.1 qs-t))).sum
theorem hinge_actual (B : Nat) (cs : List (Couple Atom A))
    (hm : cs.map Couple.model=blocks.map (blockModel B))
    (xs:Law Atom A) (qs : List WeightedQuery) (t : Nat)
    (hv : ∀ q∈qs,valid B q)
    (hr:∀ h∈xs,0<h.2→∃ x<fullPeriod B,wholeRealizes B x blocks h.1):
    hingeMass (integerLaw B xs) qs t =
      charge xs (fun _=>1) (frames [] cs) (.hinge t (weightedExpr B qs)) := by
  induction xs with
  | nil => rfl
  | cons h xs ih =>
    have ht:=ih (fun h hh hp=>hr h (by simp [hh]) hp)
    by_cases hp:0<h.2
    · have hreal:∃ x<fullPeriod B,wholeRealizes B x blocks h.1 :=
          hr h (by simp) hp
      have hAct:wholeRealizes B (realizeInt B h.1) blocks h.1:=
          (realizeInt_spec B h.1 hreal).2
      have hx:=expr_actual B (realizeInt B h.1) cs hm h.1 hAct qs hv
      simp [hingeMass,integerLaw,charge,sumN,evalE,hp] at ht ⊢
      rw [ht,hx]
    · have hz:h.2=0:=by omega
      simp [hingeMass,integerLaw,charge,sumN,evalE,hp,hz] at ht ⊢
      exact ht
theorem physical_hinge (B:Nat) (cs:List (Couple Atom A))
    (hm:cs.map Couple.model=blocks.map (blockModel B))
    (xs:Law Atom A) (qs:List WeightedQuery) (t:Nat)
    (hv:∀q∈qs,valid B q)
    (hr:∀h∈run xs (physical cs),0<h.2→
        ∃ x<fullPeriod B,wholeRealizes B x blocks h.1):
    modelDen cs * hingeMass (integerLaw B (run xs (physical cs))) qs t ≤
      denom (physical cs) * charge xs (fun _=>1) []
         (foldBackward cs (.hinge t (weightedExpr B qs))) := by
  rw [hinge_actual B cs hm _ qs t hv hr]
  apply full_backward
  intro c hc
  rw [depth_actual B cs hm c hc]
  exact weighted_finite B qs
/-- The actual witness chosen at a leaf provides every weighted integer hinge
on the same measure, not merely individual cylinder caps. The only remaining
bound on the right is a smooth-root integral of the explicit centered model. -/
theorem source_leaf_hinge {B word W target:Nat} (cuts ts:List Orig)
    (hB:6≤B) (θ:Nat→Nat) (hθ:∀m,θ m≤256)
    (fees:Block→(Atom→Nat)→Nat) (weights:List (Atom→Nat))
    (ρ:Atom→Nat) (hρ:ρ∈weights) (C:Nat) (hC:∀a,ρ a≤C)
    (hmod:∀a∈ts,0<a.1∧a.1∣fullPeriod B)
    (haudit:Audited (base B word cuts ts) W (2^B*3^B*5^B*7^B) weights
      (fromRoster [] blocks B ts θ hθ fees))
    (hmargin:(2^B*3^B*5^B*7^B)*
      (feeSum (fromRoster [] blocks B ts θ hθ fees) ρ+C*target)<
      W*mass (base B word cuts ts) ρ):
    ∃cs:List (Couple Atom A),∃μ:EP273.Source227OrbitMeasure.Measure,
      cs.map Couple.model=blocks.map (blockModel B) ∧
      EP273.Source227OrbitMeasure.domain (fullPeriod B) μ ∧
      EP273.Source227OrbitMeasure.safe μ ts ∧
      target*(Rper B*denom (physical cs))<W*EP273.Source227OrbitMeasure.total μ ∧
      (∀ qs t,(∀q∈qs,valid B q)→
        modelDen cs*hingeMass μ qs t≤
          denom (physical cs)*charge (base B word cuts ts) (fun _=>1) []
             (foldBackward cs (.hinge t (weightedExpr B qs)))) := by
  obtain ⟨cs,hm,hmass,hsafe⟩:=source_normalized cuts ts hB θ hθ fees weights ρ hρ C hC hmod haudit hmargin
  rw [roster_models] at hm
  let xs:=run (base B word cuts ts) (physical cs)
  let μ:=integerLaw B xs
  have hds:=push_safe B xs ts hsafe
  refine ⟨cs,μ,hm,hds.1,hds.2,?_,?_⟩
  · change target*(Rper B*denom (physical cs))<W*EP273.Source227OrbitMeasure.total (integerLaw B xs)
    rw [integer_total]
    simpa [Rper,prodNat,Nat.mul_assoc] using hmass
  · intro qs t hv
    exact physical_hinge B cs hm (base B word cuts ts) qs t hv
      (fun h hh hp=>by obtain ⟨x,hx,hreal,_⟩:=hsafe h hh hp;exact ⟨x,hx,hreal⟩)
#print axioms label_actual
#print axioms physical_hinge
#print axioms source_leaf_hinge
def centeredFold (ms:List (Model A)) (e:E Atom A):E Atom A :=
  match ms with
  | [] => e
  | m::ms => foldPoints m.points m.weight (centeredFold ms e)
def centeredDen (ms:List (Model A)):Nat :=
  match ms with
  | []=>1
  | m::ms=>m.den*centeredDen ms
theorem fold_only_models (cs:List (Couple Atom A)) (e:E Atom A):
    foldBackward cs e=centeredFold (cs.map Couple.model) e:=by
  induction cs with
  | nil=>rfl
  | cons c cs ih=>simp [foldBackward,centeredFold,ih]
theorem den_only_models (cs:List (Couple Atom A)):
    modelDen cs=centeredDen (cs.map Couple.model):=by
  induction cs with
  | nil=>rfl
  | cons c cs ih=>simp [modelDen,centeredDen,ih]
def haarRoot (B:Nat):Law Atom A :=
  (atomsAll (B-6) (B-4) (B-2) (B-1)).map (fun x=>((x,[]),1))
theorem root_restriction_bound (B word:Nat) (cuts ts:List Orig) (e:E Atom A):
    charge (base B word cuts ts) (fun _=>1) [] e ≤
     charge (haarRoot B) (fun _=>1) [] e := by
  unfold base originalLaw haarRoot charge
  simp only [sumN,List.map_map,Function.comp_def,Nat.one_mul]
  apply sum_mono
  intro x hx
  by_cases h:smoothKeep B ts x=true
  · simp only [h,if_true]
    simpa only [Nat.one_mul] using (Nat.mul_le_mul_right (evalE [] (x,[]) e) (EP273.Source227StageMask.maskAt_binary word cuts x.base.1 x.base.2))
  · have hv:smoothKeep B ts x=false:=Bool.eq_false_iff.mpr h
    simp [hv]
theorem physical_hinge_haar (B word:Nat) (cuts ts:List Orig)
    (cs:List (Couple Atom A))
    (hm:cs.map Couple.model=blocks.map (blockModel B))
    (qs:List WeightedQuery) (t:Nat)
    (hv:∀q∈qs,valid B q)
    (hr:∀h∈run (base B word cuts ts) (physical cs),0<h.2→
        ∃ x<fullPeriod B,wholeRealizes B x blocks h.1):
    centeredDen (blocks.map (blockModel B)) *
      hingeMass (integerLaw B (run (base B word cuts ts) (physical cs))) qs t ≤
      denom (physical cs) * charge (haarRoot B) (fun _=>1) []
         (centeredFold (blocks.map (blockModel B)) (.hinge t (weightedExpr B qs))) := by
  have h:=physical_hinge B cs hm (base B word cuts ts) qs t hv hr
  rw [den_only_models,fold_only_models,hm] at h
  exact Nat.le_trans h (Nat.mul_le_mul_left _ (root_restriction_bound B word cuts ts _))
#print axioms physical_hinge_haar
/-- Canonical right hand side independent of chosen source, cuts, or receipt.
The root integral is on full smooth Haar; the models are the original cap roster. -/
def HaarHingeSource (B target W:Nat) (ts:List Orig):Prop :=
  ∃D:Nat, ∃μ:EP273.Source227OrbitMeasure.Measure,
    0<D ∧ EP273.Source227OrbitMeasure.domain (fullPeriod B) μ ∧
    EP273.Source227OrbitMeasure.safe μ ts ∧
    target*D<W*EP273.Source227OrbitMeasure.total μ ∧
    (∀ qs t,(∀q∈qs,valid B q)→
      (Rper B * centeredDen (blocks.map (blockModel B))) * hingeMass μ qs t ≤
      D * charge (haarRoot B) (fun _=>1) []
        (centeredFold (blocks.map (blockModel B)) (.hinge t (weightedExpr B qs))))
theorem source_leaf_haar_hinge {B word W target:Nat} (cuts ts:List Orig)
    (hB:6≤B) (θ:Nat→Nat) (hθ:∀m,θ m≤256)
    (fees:Block→(Atom→Nat)→Nat) (weights:List (Atom→Nat))
    (ρ:Atom→Nat) (hρ:ρ∈weights) (C:Nat) (hC:∀a,ρ a≤C)
    (hmod:∀a∈ts,0<a.1∧a.1∣fullPeriod B)
    (haudit:Audited (base B word cuts ts) W (2^B*3^B*5^B*7^B) weights
      (fromRoster [] blocks B ts θ hθ fees))
    (hmargin:(2^B*3^B*5^B*7^B)*
      (feeSum (fromRoster [] blocks B ts θ hθ fees) ρ+C*target)<
      W*mass (base B word cuts ts) ρ):
    HaarHingeSource B target W ts := by
  obtain ⟨cs,μ,hm,hd,hs,hMass,hHinge⟩:=source_leaf_hinge cuts ts hB θ hθ fees weights ρ hρ C hC hmod haudit hmargin
  let D:=Rper B*denom (physical cs)
  refine ⟨D,μ,Nat.mul_pos (EP273.Source227WitnessEndpoint.Rper_pos B) (EP273.Source227WitnessEndpoint.physical_den_pos cs),hd,hs,hMass,?_⟩
  intro qs t hv
  have h := hHinge qs t hv
  rw [den_only_models,fold_only_models,hm] at h
  have hh:=Nat.le_trans h (Nat.mul_le_mul_left _ (root_restriction_bound B word cuts ts _))
  simpa [D,Nat.mul_assoc] using Nat.mul_le_mul_left (Rper B) hh
#print axioms source_leaf_haar_hinge
/-- Both original cylinder bounds and every weighted hinge hold on ONE actual witness. -/
def CompleteLeafHingeSource (B target W:Nat) (ts:List Orig):Prop :=
  ∃D:Nat, ∃μ:EP273.Source227OrbitMeasure.Measure,
    0<D ∧ EP273.Source227OrbitMeasure.domain (fullPeriod B) μ ∧
    EP273.Source227OrbitMeasure.safe μ ts ∧
    target*D<W*EP273.Source227OrbitMeasure.total μ ∧
    EP273.Source227OrbitMeasure.caps μ (EP273.Source227WitnessEndpoint.allowedQuery B)
      (EP273.Source227WitnessEndpoint.capLeft B) (EP273.Source227WitnessEndpoint.capRight B D) ∧
    (∀ qs t,(∀q∈qs,valid B q)→
      (Rper B * centeredDen (blocks.map (blockModel B))) * hingeMass μ qs t ≤
      D * charge (haarRoot B) (fun _=>1) []
        (centeredFold (blocks.map (blockModel B)) (.hinge t (weightedExpr B qs))))
open EP273.Source227WitnessEndpoint in
theorem source_leaf_complete_hinge {B word W target:Nat} (cuts ts:List Orig)
    (hB:6≤B) (θ:Nat→Nat) (hθ:∀m,θ m≤256)
    (fees:Block→(Atom→Nat)→Nat) (weights:List (Atom→Nat))
    (ρ:Atom→Nat) (hρ:ρ∈weights) (C:Nat) (hC:∀a,ρ a≤C)
    (hmod:∀a∈ts,0<a.1∧a.1∣fullPeriod B)
    (haudit:Audited (base B word cuts ts) W (2^B*3^B*5^B*7^B) weights
      (fromRoster [] blocks B ts θ hθ fees))
    (hmargin:(2^B*3^B*5^B*7^B)*
      (feeSum (fromRoster [] blocks B ts θ hθ fees) ρ+C*target)<
      W*mass (base B word cuts ts) ρ):
    CompleteLeafHingeSource B target W ts := by
  obtain ⟨cs,hm,hmass,hsafe⟩:=source_normalized cuts ts hB θ hθ fees weights ρ hρ C hC hmod haudit hmargin
  rw [roster_models] at hm
  let xs:=run (base B word cuts ts) (physical cs)
  let μ:=integerLaw B xs
  let D:=Rper B*denom (physical cs)
  have hds:=push_safe B xs ts hsafe
  have hr:∀h∈xs,0<h.2→∃ x<fullPeriod B,wholeRealizes B x blocks h.1 :=
    fun h hh hp=>by obtain ⟨x,hx,hreal,_⟩:=hsafe h hh hp; exact ⟨x,hx,hreal⟩
  refine ⟨D,μ,Nat.mul_pos (Rper_pos B) (physical_den_pos cs),hds.1,hds.2,?_,?_,?_⟩
  · change target*(Rper B*denom (physical cs))<W*EP273.Source227OrbitMeasure.total (integerLaw B xs)
    rw [integer_total]
    simpa [Rper,prodNat,Nat.mul_assoc] using hmass
  · intro d r ha hs
    obtain ⟨qs,hqs,hbind,hCap⟩:=integer_global_cap B word d r cuts ts hB cs hm ha.1 ha.2 hs hr
    rw [modelDen_eq,hm,capDen_models,capNum_bound B d r qs blocks hbind] at hCap
    exact hCap
  · intro qs t hv
    have hh:=physical_hinge_haar B word cuts ts cs hm qs t hv hr
    simpa [D,Nat.mul_assoc] using Nat.mul_le_mul_left (Rper B) hh
#print axioms source_leaf_complete_hinge
def parityQueries (b:Nat) (qs:List WeightedQuery):List WeightedQuery :=
  qs.filter (fun q=>decide (q.r%2=b))
theorem hits_same_parity (x:Nat) (qs:List WeightedQuery)
    (he:∀q∈qs,2∣q.m):
    weightedHits x (parityQueries (x%2) qs)=weightedHits x qs := by
  induction qs with
  | nil=>rfl
  | cons q qs ih=>
    have hm:=he q (by simp)
    have hh := ih (fun q hq=>he q (by simp [hq]))
    by_cases hp:q.r%2=x%2
    · change weightedHits x ((q::qs).filter (fun q=>decide (q.r%2=x%2)))=_
      rw [List.filter_cons,if_pos (by simp [hp])]
      change weightedHits x (q::parityQueries (x%2) qs)=weightedHits x (q::qs)
      simp [weightedHits,hh]
    · have hno:x%q.m≠q.r%q.m:=by
        intro h
        have h0:=congrArg (fun n=>n%2) h
        change x%q.m%2=q.r%q.m%2 at h0
        rw [Nat.mod_mod_of_dvd _ hm,Nat.mod_mod_of_dvd _ hm] at h0
        exact hp h0.symm
      change weightedHits x ((q::qs).filter (fun q=>decide (q.r%2=x%2)))=_
      rw [List.filter_cons,if_neg (by simp [hp])]
      change weightedHits x (parityQueries (x%2) qs)=weightedHits x (q::qs)
      simp [weightedHits,hno,hh]
theorem split_hinge (a b t:Nat):(a-t)+(b-t)≤a+b-t := by omega
theorem hinge_parity_exact (μ:EP273.Source227OrbitMeasure.Measure)
    (qs:List WeightedQuery) (t:Nat) (he:∀q∈qs,2∣q.m):
    hingeMass μ qs t =
      hingeMass (μ.filter (fun z=>decide (z.1%2=0))) (parityQueries 0 qs) t +
      hingeMass (μ.filter (fun z=>decide (z.1%2=1))) (parityQueries 1 qs) t := by
  induction μ with
  | nil=>rfl
  | cons z μ ih=>
    have hh:=hits_same_parity z.1 qs he
    have hp:z.1%2=0∨z.1%2=1:=by omega
    rcases hp with hp|hp
    · have hn:z.1%2≠1:=by omega
      simp only [hp] at hh
      simp [hingeMass,hp,hn,hh] at ih ⊢
      omega
    · have hn:z.1%2≠0:=by omega
      simp only [hp] at hh
      simp [hingeMass,hp,hn,hh] at ih ⊢
      omega
#print axioms hinge_parity_exact
end EP273.StrongSourceBridge
