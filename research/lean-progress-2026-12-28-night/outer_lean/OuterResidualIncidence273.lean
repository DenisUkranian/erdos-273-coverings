import OuterPivotCritical273

namespace EP273.CliqueLLL
open EP273.Reduction
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedVariables false

/-- Exact Fubini for finite integer sums, including arbitrary nonuniform
weights. -/
theorem nsum_fubini (xs ys : List Nat) (f : Nat→Nat→Nat) :
    nsum (fun x=>nsum (f x) ys) xs = nsum (fun y=>nsum (fun x=>f x y) xs) ys := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons b bs ih => simpa [nsum] using ih
  | cons a as ih =>
    change nsum (f a) ys + nsum (fun x=>nsum (f x) ys) as =
      nsum (fun y=>f a y + nsum (fun x=>f x y) as) ys
    rw [ih, nsum_add]

def outsideEvents (L : LiteralEvents) (E B : List Nat) : List Nat :=
  E.filter (fun e=> (L.support e).any (fun p=>B.contains p))

def insideEvents (L : LiteralEvents) (E B : List Nat) : List Nat :=
  E.filter (fun e=> !((L.support e).any (fun p=>B.contains p)))

def realGate (L : LiteralEvents) (x : Assignment) : Bool :=
  L.space.coords.all (fun p=>(L.realAtoms p).contains (x p))

/-- General submeasure: integer weight F can represent a correlated
good-axis kernel times soft trimmed masses on the other axes. All
original axes retain their actual domains. The inside events are
removed explicitly, not assumed independent. -/
def residualBase (L : LiteralEvents) (E B : List Nat) (F : Assignment→Nat)
    (x : Assignment) : Nat :=
  F x*bInd (realGate L x)*bInd (avoidGate L (insideEvents L E B) x)

def residualMass (L : LiteralEvents) (E B : List Nat) (F : Assignment→Nat) :=
  mass L.space (residualBase L E B F)

def residualReturn (L : LiteralEvents) (E B : List Nat) (F : Assignment→Nat)
    (e : Nat) :=
  mass L.space (fun x=>residualBase L E B F x*bInd (eventGate L e x))

def residualIncidence (L : LiteralEvents) (E B : List Nat) (F : Assignment→Nat)
    (p : Nat) :=
  nsum (fun e=>if p∈L.support e then residualReturn L E B F e else 0)
    (outsideEvents L E B)

def chargeCount (L : LiteralEvents) (B : List Nat) (e : Nat) : Nat :=
  (B.filter (fun p=>(L.support e).contains p)).length

theorem nsum_incidence_one (B S : List Nat) (w : Nat) :
    nsum (fun p=>if p∈S then w else 0) B =
      (B.filter (fun p=>S.contains p)).length*w := by
  induction B with
  | nil => simp [nsum]
  | cons p B ih =>
    by_cases h:p∈S
    · simp [nsum,List.contains_iff_mem,h] at *
      rw [Nat.add_mul]
      simpa [Nat.add_comm] using congrArg (fun n=>w+n) ih
    · simp [nsum,List.contains_iff_mem,h] at *
      exact ih

/-- Count each residual event once per charged incident coordinate.
No assumption of independence or disjointness of the events. -/
theorem residual_incidence_identity (L : LiteralEvents) (E B : List Nat) (F : Assignment→Nat) :
    nsum (residualIncidence L E B F) B =
      nsum (fun e=>chargeCount L B e*residualReturn L E B F e) (outsideEvents L E B) := by
  unfold residualIncidence
  rw [nsum_fubini]
  unfold nsum
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  exact nsum_incidence_one B (L.support e) (residualReturn L E B F e)

/-- If all residual labels have at least r charged incidences then
their total return weight is at most the incidence sum divided by r.
For rank≥2 with all coordinates charged, r=2; for arbitrary hybrid
subset B, r=1. -/
theorem residual_return_le (L : LiteralEvents) (E B : List Nat) (F : Assignment→Nat) (r : Nat)
    (h : ∀ e∈outsideEvents L E B,r≤chargeCount L B e) :
    r*nsum (residualReturn L E B F) (outsideEvents L E B) ≤
      nsum (residualIncidence L E B F) B := by
  rw [residual_incidence_identity,←nsum_mul_left]
  exact nsum_mono _ _ _ (fun e he=>Nat.mul_le_mul_right _ (h e he))

/-- A strict rank-weighted return budget proves a genuine real survivor
for every original event, even with arbitrary correlated base F.
The residual return mass is always computed under this SAME F. -/
theorem residual_incidence_survives (L : LiteralEvents) (E B : List Nat) (F : Assignment→Nat)
    (r : Nat)
    (hr : ∀ e∈outsideEvents L E B,r≤chargeCount L B e)
    (H : nsum (residualIncidence L E B F) B < r*residualMass L E B F) :
    ∃ x : Assignment,realGate L x=true ∧ avoidGate L E x=true := by
  classical
  apply Classical.byContradiction
  intro hn
  have hpoint : ∀ x,residualBase L E B F x ≤
      nsum (fun e=>residualBase L E B F x*bInd (eventGate L e x)) (outsideEvents L E B) := by
    intro x
    by_cases hzero : residualBase L E B F x=0
    · simp [hzero]
    · have hreal : realGate L x=true := by
        cases h:realGate L x
        · simp [residualBase,h,bInd] at hzero
        · rfl
      have hin : avoidGate L (insideEvents L E B) x=true := by
        cases h:avoidGate L (insideEvents L E B) x
        · simp [residualBase,h,bInd] at hzero
        · rfl
      have hfail : avoidGate L E x=false := by
        cases h:avoidGate L E x
        · rfl
        · exact False.elim (hn ⟨x,hreal,h⟩)
      have he : ∃ e∈E,eventGate L e x=true := by
        apply Classical.byContradiction
        intro hf
        have hh : avoidGate L E x=true := by
          apply List.all_eq_true.mpr
          intro e he
          cases hb:eventGate L e x
          · rfl
          · exact False.elim (hf ⟨e,he,hb⟩)
        rw [hh] at hfail
        contradiction
      obtain ⟨e,he,hh⟩:=he
      have hout : e∈outsideEvents L E B := by
        unfold outsideEvents
        apply List.mem_filter.mpr
        refine ⟨he,?_⟩
        cases hb: (L.support e).any (fun p=>B.contains p)
        · have he' : e∈insideEvents L E B := by
            unfold insideEvents
            exact List.mem_filter.mpr ⟨he,by rw [hb]; rfl⟩
          have h := List.all_eq_true.mp hin e he'
          simp [hh] at h
        · rfl
      have h := nsum_term_le (outsideEvents L E B)
        (fun j=>residualBase L E B F x*bInd (eventGate L j x)) e hout
      simpa [hh,bInd] using h
  have hm := mass_mono L.space _ _ hpoint
  change residualMass L E B F ≤ mass L.space
    (fun x=>nsum (fun e=>residualBase L E B F x*bInd (eventGate L e x)) (outsideEvents L E B)) at hm
  unfold nsum at hm
  rw [mass_sum] at hm
  change residualMass L E B F ≤ nsum (residualReturn L E B F) (outsideEvents L E B) at hm
  have hret:=residual_return_le L E B F r hr
  have hh:=Nat.le_trans (Nat.mul_le_mul_left r hm) hret
  omega

/-- Direct source CRT decode of the hybrid certified survivor. -/
theorem canonical_residual_excludes (xs : List Class) (L : LiteralEvents)
    (E B : List Nat) (F : Assignment→Nat) (dim : Nat→Nat) (fixed : List (Nat×Nat))
    (C : CanonicalProjectionInventory xs L E dim fixed)
    (hCRT : CoordinateOK (L.space.coords.map dim++fixed.map Prod.fst))
    (hfixed : ∀ t∈fixed,t.2<t.1)
    (hreal : ∀ p∈L.space.coords,∀ y∈L.realAtoms p,y<dim p)
    (r : Nat) (hr : ∀ e∈outsideEvents L E B,r≤chargeCount L B e)
    (H : nsum (residualIncidence L E B F) B < r*residualMass L E B F) :
    ¬ IntCover xs := by
  obtain ⟨x,hx,hav⟩:=residual_incidence_survives L E B F r hr H
  have hxr : ∀ p∈L.space.coords,x p∈L.realAtoms p := by
    intro p hp
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hx p hp)
  obtain ⟨n,hn⟩:=critical_literal_decode xs L E dim fixed C hCRT hfixed hreal x hav hxr
  intro hc
  obtain ⟨a,ha,hh⟩:=int_to_nat_cover xs hc n
  exact hn a ha hh

/-- Generic delayed-event return: first avoid one part of the original
inventory, then pay an exact union bound for the rest under the SAME
(nonnegative, possibly correlated) submeasure. -/
def stagedBase (L : LiteralEvents) (pre : List Nat) (F : Assignment→Nat) (x : Assignment) : Nat :=
  F x*bInd (realGate L x)*bInd (avoidGate L pre x)

def stagedReturn (L : LiteralEvents) (pre : List Nat) (F : Assignment→Nat) (e : Nat) :=
  mass L.space (fun x=>stagedBase L pre F x*bInd (eventGate L e x))

theorem staged_return_survives (L : LiteralEvents) (E pre post : List Nat) (F : Assignment→Nat)
    (hE : ∀ e∈E,e∈pre ∨ e∈post)
    (H : nsum (stagedReturn L pre F) post < mass L.space (stagedBase L pre F)) :
    ∃ x : Assignment,realGate L x=true ∧ avoidGate L E x=true := by
  classical
  apply Classical.byContradiction
  intro hn
  have hpoint : ∀ x,stagedBase L pre F x ≤
      nsum (fun e=>stagedBase L pre F x*bInd (eventGate L e x)) post := by
    intro x
    by_cases hz:stagedBase L pre F x=0
    · simp [hz]
    · have hr : realGate L x=true := by
        cases ha:realGate L x
        · simp [stagedBase,ha,bInd] at hz
        · rfl
      have hp : avoidGate L pre x=true := by
        cases ha:avoidGate L pre x
        · simp [stagedBase,ha,bInd] at hz
        · rfl
      have he : ∃ e∈E,eventGate L e x=true := by
        apply Classical.byContradiction
        intro he'
        have hav : avoidGate L E x=true := by
          apply List.all_eq_true.mpr
          intro e hm
          cases hb:eventGate L e x
          · rfl
          · exact False.elim (he' ⟨e,hm,hb⟩)
        exact hn ⟨x,hr,hav⟩
      obtain ⟨e,he,hh⟩:=he
      have hpost : e∈post := by
        rcases hE e he with hin|hout
        · have hv := List.all_eq_true.mp hp e hin
          simp [hh] at hv
        · exact hout
      have h := nsum_term_le post (fun j=>stagedBase L pre F x*bInd (eventGate L j x)) e hpost
      simpa [hh,bInd] using h
  have hm := mass_mono L.space _ _ hpoint
  unfold nsum at hm
  rw [mass_sum] at hm
  change mass L.space (stagedBase L pre F) ≤ nsum (stagedReturn L pre F) post at hm
  omega

/-- High-rank labels are returned with their full exact mass; low-rank
labels that meet B use an incidence count. The pre-kernel avoids only
low-rank labels supported outside B. This separates arbitrary high
rank contributions without mixing measures or double charging. -/
def lowRankEvents (L : LiteralEvents) (E : List Nat) (cutRank : Nat) :=
  E.filter (fun e=>decide ((L.support e).length<cutRank))

def highRankEvents (L : LiteralEvents) (E : List Nat) (cutRank : Nat) :=
  E.filter (fun e=>decide (cutRank≤(L.support e).length))

def rankPre (L : LiteralEvents) (E B : List Nat) (cutRank : Nat) :=
  insideEvents L (lowRankEvents L E cutRank) B

def rankLowReturn (L : LiteralEvents) (E B : List Nat) (cutRank : Nat) :=
  outsideEvents L (lowRankEvents L E cutRank) B

def rankLowIncidence (L : LiteralEvents) (E B : List Nat) (cutRank : Nat)
    (F : Assignment→Nat) (p : Nat) :=
  nsum (fun e=>if p∈L.support e then stagedReturn L (rankPre L E B cutRank) F e else 0)
    (rankLowReturn L E B cutRank)

theorem rank_low_incidence (L : LiteralEvents) (E B : List Nat) (cutRank : Nat)
    (F : Assignment→Nat) (r : Nat)
    (hr : ∀ e∈rankLowReturn L E B cutRank,r≤chargeCount L B e) :
    r*nsum (stagedReturn L (rankPre L E B cutRank) F) (rankLowReturn L E B cutRank) ≤
      nsum (rankLowIncidence L E B cutRank F) B := by
  unfold rankLowIncidence
  rw [nsum_fubini,←nsum_mul_left]
  apply nsum_mono
  intro e he
  rw [nsum_incidence_one]
  exact Nat.mul_le_mul_right _ (hr e he)

theorem nsum_append_exact (f : Nat→Nat) (as bs : List Nat) :
    nsum f (as++bs)=nsum f as+nsum f bs := by
  induction as with
  | nil => simp [nsum]
  | cons a as ih =>
    simp only [nsum,List.cons_append,List.map_cons,List.sum_cons] at *
    omega

theorem rank_split_survives (L : LiteralEvents) (E B : List Nat) (cutRank r : Nat)
    (F : Assignment→Nat) (hrpos : 0<r)
    (hr : ∀ e∈rankLowReturn L E B cutRank,r≤chargeCount L B e)
    (H : nsum (rankLowIncidence L E B cutRank F) B +
         r*nsum (stagedReturn L (rankPre L E B cutRank) F) (highRankEvents L E cutRank) <
         r*mass L.space (stagedBase L (rankPre L E B cutRank) F)) :
    ∃ x : Assignment,realGate L x=true ∧ avoidGate L E x=true := by
  apply staged_return_survives L E (rankPre L E B cutRank)
    (rankLowReturn L E B cutRank ++ highRankEvents L E cutRank) F
  · intro e he
    by_cases hlow:(L.support e).length<cutRank
    · have hle : e∈lowRankEvents L E cutRank := by simp [lowRankEvents,he,hlow]
      cases hb : (L.support e).any (fun p=>B.contains p) with
      | false =>
        left
        unfold rankPre insideEvents
        exact List.mem_filter.mpr ⟨hle,by rw [hb]; rfl⟩
      | true =>
        right
        apply List.mem_append.mpr
        left
        exact List.mem_filter.mpr ⟨hle,hb⟩
    · right
      apply List.mem_append.mpr
      right
      simp [highRankEvents,he,Nat.le_of_not_gt hlow]
  · rw [nsum_append_exact]
    apply Nat.lt_of_mul_lt_mul_left
    rw [Nat.mul_add]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (rank_low_incidence L E B cutRank F r hr) _) H

theorem canonical_rank_split_excludes (xs : List Class) (L : LiteralEvents)
    (E B : List Nat) (F : Assignment→Nat) (dim : Nat→Nat) (fixed : List (Nat×Nat))
    (C : CanonicalProjectionInventory xs L E dim fixed)
    (hCRT : CoordinateOK (L.space.coords.map dim++fixed.map Prod.fst))
    (hfixed : ∀ t∈fixed,t.2<t.1)
    (hreal : ∀ p∈L.space.coords,∀ y∈L.realAtoms p,y<dim p)
    (cutRank r : Nat) (hrpos : 0<r)
    (hr : ∀ e∈rankLowReturn L E B cutRank,r≤chargeCount L B e)
    (H : nsum (rankLowIncidence L E B cutRank F) B +
         r*nsum (stagedReturn L (rankPre L E B cutRank) F) (highRankEvents L E cutRank) <
         r*mass L.space (stagedBase L (rankPre L E B cutRank) F)) : ¬IntCover xs := by
  obtain ⟨x,hx,hav⟩:=rank_split_survives L E B cutRank r F hrpos hr H
  have hxr : ∀ p∈L.space.coords,x p∈L.realAtoms p := by
    intro p hp
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hx p hp)
  obtain ⟨n,hn⟩:=critical_literal_decode xs L E dim fixed C hCRT hfixed hreal x hav hxr
  intro hc
  obtain ⟨a,ha,hh⟩:=int_to_nat_cover xs hc n
  exact hn a ha hh

/-- Same actual inner residue and label inventory as the previous
canonical routes. F is a nonnegative joint submeasure weight on the
outer product; the numerical strict inequality is still required. -/
structure ActualRankSplitBudget (xs : List Class) (coords inner : List Nat)
    (hn : coords.Nodup) (n : Nat) where
  weight : Nat→Nat→Nat
  massPos : 0<totalMass (actualProductSpace xs coords (fun d=>d) (innerPointSlots inner n) weight) coords
  B : List Nat
  F : Assignment→Nat
  cutRank : Nat
  r : Nat
  rPos : 0<r
  rankBound :
    let L:=actualLiteralEvents xs coords (fun d=>d) (innerPointSlots inner n) weight hn massPos
    let E:=actualMixedEvents xs coords (fun d=>d) (innerPointSlots inner n)
    ∀ e∈rankLowReturn L E B cutRank,r≤chargeCount L B e
  strict :
    let L:=actualLiteralEvents xs coords (fun d=>d) (innerPointSlots inner n) weight hn massPos
    let E:=actualMixedEvents xs coords (fun d=>d) (innerPointSlots inner n)
    nsum (rankLowIncidence L E B cutRank F) B +
      r*nsum (stagedReturn L (rankPre L E B cutRank) F) (highRankEvents L E cutRank) <
      r*mass L.space (stagedBase L (rankPre L E B cutRank) F)

theorem actual_rank_split_excludes (xs : List Class) (coords inner : List Nat)
    (cut n : Nat) (ha : ExactCutAxes xs cut coords inner)
    (havoid : ∀ a∈xs,a.modulus∣prodNat inner→¬Hits a n)
    (D : ActualRankSplitBudget xs coords inner ha.1 n) : ¬IntCover xs := by
  let fixed := innerPointSlots inner n
  let L := actualLiteralEvents xs coords (fun d=>d) fixed D.weight ha.1 D.massPos
  let E := actualMixedEvents xs coords (fun d=>d) fixed
  have hz : ∀ a∈xs,fixedCompatible a fixed→actualSupport coords (fun d=>d) a≠[] := by
    apply zeroAvoid_of_actual_inner_survivor xs coords inner (fun d=>d) n
    · simpa using ha.2.2.2.1
    · simpa using ha.2.2.2.2
    · exact havoid
  let C := actualCanonicalInventory xs coords (fun d=>d) fixed D.weight ha.1 D.massPos hz
  have hcrt : CoordinateOK (L.space.coords.map (fun d=>d)++fixed.map Prod.fst) := by
    simpa [L,actualLiteralEvents,actualProductSpace,fixed,innerPointSlots,List.map_map,Function.comp_def] using ha.2.2.2.1
  have hf : ∀ t∈fixed,t.2<t.1 := by
    intro t ht
    obtain ⟨d,hd,rfl⟩:=List.mem_map.mp ht
    exact Nat.mod_lt n (coordinateOK_member_pos inner (coordinateOK_suffix coords inner ha.2.2.2.1) d hd)
  have hb : ∀ p∈L.space.coords,∀ a∈L.realAtoms p,a<p :=
    fun p hp a hmem=>actualPureAtoms_bound _ _ _ _ _ _ hmem
  exact canonical_rank_split_excludes xs L E D.B D.F (fun d=>d) fixed C hcrt hf hb
    D.cutRank D.r D.rPos D.rankBound D.strict

/-- Rank split requires one genuine inner representative with a
coherent strict submeasure budget. The universal construction is
the OPEN mathematical obligation, not an assumed theorem here. -/
def RankSplitCutObligation (cut : Nat) : Prop :=
  ∀ xs : List Class,Legal xs →
    ∀ coords inner : List Nat,∀ ha : ExactCutAxes xs cut coords inner,
      ∃ n<prodNat inner,
        (∀ a∈xs,a.modulus∣prodNat inner→¬Hits a n) ∧
        Nonempty (ActualRankSplitBudget xs coords inner ha.1 n)

theorem original_from_rank_split_cut29 (H : RankSplitCutObligation 29) :
    ∀ xs : List Class,Legal xs→¬IntCover xs := by
  intro xs hl
  obtain ⟨coords,inner,ha⟩:=ActualAxes.legal_actual_crt_axes xs hl 29
  obtain ⟨n,_,hs,⟨D⟩⟩:=H xs hl coords inner ha
  exact actual_rank_split_excludes xs coords inner 29 n ha hs D

#print axioms canonical_rank_split_excludes
#print axioms actual_rank_split_excludes
#print axioms original_from_rank_split_cut29
#print axioms staged_return_survives
#print axioms rank_low_incidence
#print axioms rank_split_survives
#print axioms residual_incidence_identity
#print axioms residual_return_le
#print axioms residual_incidence_survives
#print axioms canonical_residual_excludes
end EP273.CliqueLLL
