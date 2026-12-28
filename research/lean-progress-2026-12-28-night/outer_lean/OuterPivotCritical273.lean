import OuterCriticalAxis273

namespace EP273.CliqueLLL
open EP273.Reduction
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedVariables false

/-- Exact residual support and compatibility after fixing any block of
coordinates. A hit event of remaining rank one is a unary exclusion;
a hit event of remaining rank zero invalidates the chosen pivot. -/
def pivotSupport (L : LiteralEvents) (H : List Nat) (e : Nat) : List Nat :=
  (L.support e).filter (fun p=> !(H.contains p))

def pivotCompatible (L : LiteralEvents) (H : List Nat) (y : Assignment) (e : Nat) : Bool :=
  (L.support e).all (fun p => !(H.contains p) || localGate L e p (y p))

def pivotUnary (L : LiteralEvents) (H : List Nat) (y : Assignment) (e p a : Nat) : Bool :=
  pivotCompatible L H y e && decide (pivotSupport L H e=[p]) && localGate L e p a

def pivotRealAtoms (L : LiteralEvents) (events H : List Nat) (y : Assignment) (p : Nat) : List Nat :=
  (L.realAtoms p).filter (fun a=>events.all (fun e=> !pivotUnary L H y e p a))

def pivotMixed (L : LiteralEvents) (events H : List Nat) (y : Assignment) : List Nat :=
  events.filter (fun e=>pivotCompatible L H y e && decide (2≤(pivotSupport L H e).length))

def pivotInternalSafe (L : LiteralEvents) (events H : List Nat) (y : Assignment) : Prop :=
  ∀ e∈events, pivotSupport L H e=[] → pivotCompatible L H y e=false

def pivotSpace (L : LiteralEvents) (H : List Nat) : ProductSpace :=
  { L.space with coords := L.space.coords.filter (fun p=> !(H.contains p)) }

theorem positive_product_member (f : Nat→Nat) (ps : List Nat) (H : 0<prod f ps) :
    ∀ p∈ps,0<f p := by
  induction ps with
  | nil => simp
  | cons a as ih =>
    have hh : 0<f a*prod f as := H
    intro p hp
    rcases List.mem_cons.mp hp with h|h
    · subst p
      by_cases hz : f a=0
      · simp [hz] at hh
      · omega
    · apply ih ?_ p h
      by_cases hz : prod f as=0
      · simp [hz] at hh
      · omega

def pivotLiteral (L : LiteralEvents) (events H : List Nat) (y : Assignment) : LiteralEvents :=
  { space := pivotSpace L H
    support := pivotSupport L H
    realAtoms := pivotRealAtoms L events H y
    cyl := L.cyl
    coordsND := L.coordsND.filter _
    atomsND := fun p hp=>L.atomsND p (List.mem_filter.mp hp).1
    supportCoords := by
      intro e p hp
      have hh := List.mem_filter.mp hp
      exact List.mem_filter.mpr ⟨L.supportCoords e p hh.1,hh.2⟩
    realSubset := fun p a ha=>L.realSubset p a (List.mem_filter.mp ha).1
    massPos := by
      unfold totalMass
      apply prod_pos
      intro p hp
      exact positive_product_member (coordMass L.space) L.space.coords L.massPos p (List.mem_filter.mp hp).1 }

theorem pivot_residual_rank (L : LiteralEvents) (events H : List Nat) (y : Assignment)
    (hnd : ∀ e∈events,(L.support e).Nodup) :
    ∀ e∈pivotMixed L events H y,
      2≤((pivotLiteral L events H y).support e).length ∧
        ((pivotLiteral L events H y).support e).Nodup := by
  intro e he
  have hh := List.mem_filter.mp he
  have hr := hh.2
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hr
  exact ⟨hr.2,(hnd e hh.1).filter _⟩

/-- Every surviving residual assignment extends the fixed block to an
assignment avoiding ALL original events, including unary and internal
events (not just surviving mixed labels). -/
theorem pivot_extend_survivor (L : LiteralEvents) (events H : List Nat) (y x : Assignment)
    (hpiv : ∀ p∈H,y p∈L.realAtoms p)
    (hsafe : pivotInternalSafe L events H y)
    (hx : ∀ p∈(pivotLiteral L events H y).space.coords,x p∈(pivotLiteral L events H y).realAtoms p)
    (hav : avoidGate (pivotLiteral L events H y) (pivotMixed L events H y) x=true) :
    ∃ z : Assignment,(∀ p∈L.space.coords,z p∈L.realAtoms p) ∧ avoidGate L events z=true := by
  classical
  let z : Assignment := fun p=>if p∈H then y p else x p
  have hout : ∀ p∈L.space.coords,p∉H → p∈(pivotLiteral L events H y).space.coords := by
    intro p hp hn
    change p∈L.space.coords.filter (fun r=> !(H.contains r))
    simp [hp,hn]
  have hz : ∀ p∈L.space.coords,z p∈L.realAtoms p := by
    intro p hp
    by_cases hh:p∈H
    · simpa [z,hh] using hpiv p hh
    · have hxr := hx p (hout p hp hh)
      have hr := (List.mem_filter.mp hxr).1
      simpa [z,hh] using hr
  refine ⟨z,hz,?_⟩
  apply List.all_eq_true.mpr
  intro e he
  by_cases hhit:eventGate L e z=true
  · exfalso
    have hc : pivotCompatible L H y e=true := by
      apply List.all_eq_true.mpr
      intro p hp
      by_cases hh:p∈H
      · have hloc:=List.all_eq_true.mp hhit p hp
        simpa [z,hh,List.contains_iff_mem] using hloc
      · simp [List.contains_iff_mem,hh]
    have hrem : ∀ p∈pivotSupport L H e,
        x p∈pivotRealAtoms L events H y p ∧ localGate L e p (x p)=true := by
      intro p hp
      have hpp := List.mem_filter.mp hp
      have hn : p∉H := by simpa [List.contains_iff_mem] using hpp.2
      have hreal := hx p (hout p (L.supportCoords e p hpp.1) hn)
      have hloc := List.all_eq_true.mp hhit p hpp.1
      exact ⟨hreal,by simpa [z,hn] using hloc⟩
    cases hS:pivotSupport L H e with
    | nil =>
      have hf := hsafe e he hS
      rw [hc] at hf
      contradiction
    | cons p ps =>
      cases hps:ps with
      | nil =>
        have hp : p∈pivotSupport L H e := by simp [hS]
        obtain ⟨hr,hl⟩ := hrem p hp
        have hh := List.all_eq_true.mp (List.mem_filter.mp hr).2 e he
        simp [pivotUnary,hc,hS,hps,hl] at hh
      | cons q more =>
        have hem : e∈pivotMixed L events H y := by simp [pivotMixed,he,hc,hS,hps]
        have hnew : eventGate (pivotLiteral L events H y) e x=true := by
          apply List.all_eq_true.mpr
          intro r hr
          obtain ⟨hreal,hl⟩ := hrem r hr
          have hex : L.cyl e r (x r)=true := by
            have hg := hl
            simp only [localGate,Bool.and_eq_true] at hg
            exact hg.2
          have hmem : (pivotRealAtoms L events H y r).contains (x r)=true :=
            List.contains_iff_mem.mpr hreal
          simp [localGate,pivotLiteral,hmem,hex,hreal]
        have hh := List.all_eq_true.mp hav e hem
        simp [hnew] at hh
  · cases hb:eventGate L e z <;> simp [hb] at hhit ⊢

theorem pivot_critical_survives (L : LiteralEvents) (events H : List Nat) (y : Assignment)
    (hpiv : ∀ p∈H,y p∈L.realAtoms p)
    (hsafe : pivotInternalSafe L events H y)
    (hnd : ∀ e∈events,(L.support e).Nodup)
    (Hcharge : nsum (criticalCharge (pivotLiteral L events H y) (pivotMixed L events H y))
      (pivotLiteral L events H y).space.coords<2) :
    ∃ z : Assignment,(∀ p∈L.space.coords,z p∈L.realAtoms p) ∧ avoidGate L events z=true := by
  obtain ⟨x,hx,hav⟩:=critical_charge_survives _ _ (pivot_residual_rank L events H y hnd) Hcharge
  exact pivot_extend_survivor L events H y x hpiv hsafe hx hav

/-- Invalid fixed choices, including an internal hit or an empty pure
pivot domain, incur charge 2. Otherwise the exact residual charge
counts remaining empty/critical axes. -/
noncomputable def pivotChoiceCharge (L : LiteralEvents) (events H : List Nat) (y : Assignment) : Nat := by
  classical
  exact if (∀ p∈H,p∈L.space.coords ∧ y p∈L.realAtoms p) ∧ pivotInternalSafe L events H y
    then nsum (criticalCharge (pivotLiteral L events H y) (pivotMixed L events H y))
      (pivotLiteral L events H y).space.coords else 2

theorem pivot_choice_survives (L : LiteralEvents) (events H : List Nat) (y : Assignment)
    (hnd : ∀ e∈events,(L.support e).Nodup)
    (Hcharge : pivotChoiceCharge L events H y<2) :
    ∃ z : Assignment,(∀ p∈L.space.coords,z p∈L.realAtoms p) ∧ avoidGate L events z=true := by
  classical
  by_cases hl : (∀ p∈H,p∈L.space.coords ∧ y p∈L.realAtoms p) ∧ pivotInternalSafe L events H y
  · simp only [pivotChoiceCharge,if_pos hl] at Hcharge
    exact pivot_critical_survives L events H y (fun p hp=>(hl.1 p hp).2) hl.2 hnd Hcharge
  · simp only [pivotChoiceCharge,if_neg hl] at Hcharge
    omega

def actualPivotLiteral (xs : List Class) (coords inner : List Nat) (hnd : coords.Nodup)
    (n : Nat) : LiteralEvents :=
  let fixed := innerPointSlots inner n
  actualLiteralEvents xs coords (fun d=>d) fixed (fun _ _=>1) hnd
    (prod_pos _ _ (by intro p hp; change 0<nsum (fun _=>1) (p::actualPureAtoms xs coords (fun d=>d) fixed p); simp [nsum]; omega))

noncomputable def actualPivotCharge (xs : List Class) (coords inner : List Nat)
    (hnd : coords.Nodup) (n : Nat) (H : List Nat) (y : Assignment) : Nat :=
  pivotChoiceCharge (actualPivotLiteral xs coords inner hnd n)
    (actualMixedEvents xs coords (fun d=>d) (innerPointSlots inner n)) H y

theorem actual_pivot_excludes (xs : List Class) (coords inner : List Nat)
    (cut n : Nat) (ha : ExactCutAxes xs cut coords inner)
    (havoid : ∀ a∈xs,a.modulus∣prodNat inner→¬Hits a n)
    (H : List Nat) (y : Assignment)
    (hcharge : actualPivotCharge xs coords inner ha.1 n H y<2) : ¬IntCover xs := by
  let fixed := innerPointSlots inner n
  have hm : 0<totalMass (actualProductSpace xs coords (fun d=>d) fixed (fun _ _=>1)) coords :=
    prod_pos _ _ (by intro p hp; change 0<nsum (fun _=>1) (p::actualPureAtoms xs coords (fun d=>d) fixed p); simp [nsum]; omega)
  let L := actualLiteralEvents xs coords (fun d=>d) fixed (fun _ _=>1) ha.1 hm
  let E := actualMixedEvents xs coords (fun d=>d) fixed
  have hz : ∀ a∈xs,fixedCompatible a fixed→actualSupport coords (fun d=>d) a≠[] := by
    apply zeroAvoid_of_actual_inner_survivor xs coords inner (fun d=>d) n
    · simpa using ha.2.2.2.1
    · simpa using ha.2.2.2.2
    · exact havoid
  let C := actualCanonicalInventory xs coords (fun d=>d) fixed (fun _ _=>1) ha.1 hm hz
  have hcrt : CoordinateOK (L.space.coords.map (fun d=>d)++fixed.map Prod.fst) := by
    simpa [L,actualLiteralEvents,actualProductSpace,fixed,innerPointSlots,List.map_map,Function.comp_def] using ha.2.2.2.1
  have hf : ∀ t∈fixed,t.2<t.1 := by
    intro t ht
    obtain ⟨d,hd,rfl⟩:=List.mem_map.mp ht
    exact Nat.mod_lt n (coordinateOK_member_pos inner (coordinateOK_suffix coords inner ha.2.2.2.1) d hd)
  have hb : ∀ p∈L.space.coords,∀ a∈L.realAtoms p,a<p :=
    fun p hp a hmem=>actualPureAtoms_bound _ _ _ _ _ _ hmem
  have hnd : ∀ e∈E,(L.support e).Nodup :=
    fun e _=>canonical_support_nodup xs L E (fun d=>d) fixed C e
  obtain ⟨z,hz',hav⟩:=pivot_choice_survives L E H y hnd hcharge
  obtain ⟨m,hm'⟩:=critical_literal_decode xs L E (fun d=>d) fixed C hcrt hf hb z hav hz'
  intro hc
  obtain ⟨a,ha',hh⟩:=int_to_nat_cover xs hc m
  exact hm' a ha' hh

/-- Pivot choices may vary with inner residue, including no pivot,
or any finite block. Only the mean exact charge on the genuine inner
measure is required; invalid pivots automatically charge 2. -/
def PivotAverageCutObligation (cut : Nat) : Prop :=
  ∀ xs : List Class,Legal xs →
    ∀ coords inner : List Nat,∀ ha : ExactCutAxes xs cut coords inner,
      ∃ (w : Nat→Nat) (H : Nat→List Nat) (y : Nat→Assignment),
        (∀ n<prodNat inner,0<w n→∀ a∈xs,a.modulus∣prodNat inner→¬Hits a n) ∧
        nsum (fun n=>w n*actualPivotCharge xs coords inner ha.1 n (H n) (y n)) (List.range (prodNat inner)) <
        nsum (fun n=>w n*2) (List.range (prodNat inner))

theorem original_from_pivot_average_cut29 (H : PivotAverageCutObligation 29) :
    ∀ xs : List Class,Legal xs→¬IntCover xs := by
  intro xs hl
  obtain ⟨coords,inner,ha⟩:=ActualAxes.legal_actual_crt_axes xs hl 29
  obtain ⟨w,B,y,hs,havg⟩:=H xs hl coords inner ha
  obtain ⟨n,hn,hw,hcharge⟩:=weighted_strict_witness _ _ _ _ havg
  exact actual_pivot_excludes xs coords inner 29 n ha (hs n (List.mem_range.mp hn) hw) (B n) (y n) hcharge

/-- A constructive finite random choice of pivot blocks and atoms,
with arbitrary correlations inside the block. No independence of
event indicators is assumed. -/
structure RandomPivotRows (xs : List Class) (coords inner : List Nat)
    (hnd : coords.Nodup) where
  w : Nat→Nat
  choices : Nat→List Nat
  law : Nat→Nat→Nat
  block : Nat→Nat→List Nat
  value : Nat→Nat→Assignment
  lawPos : ∀ n<prodNat inner,0<nsum (law n) (choices n)
  support : ∀ n<prodNat inner,0<w n→∀ a∈xs,a.modulus∣prodNat inner→¬Hits a n

variable {xs : List Class} {coords inner : List Nat} {hnd : coords.Nodup}

def RandomPivotRows.rows (_ : RandomPivotRows xs coords inner hnd) : List Nat :=
  List.range (prodNat inner)

noncomputable def RandomPivotRows.num (R : RandomPivotRows xs coords inner hnd) (n : Nat) : Nat :=
  nsum (fun j=>R.law n j * actualPivotCharge xs coords inner hnd n (R.block n j) (R.value n j))
    (R.choices n)

def RandomPivotRows.den (R : RandomPivotRows xs coords inner hnd) (n : Nat) : Nat :=
  nsum (fun j=>R.law n j*2) (R.choices n)

theorem RandomPivotRows.denPos (R : RandomPivotRows xs coords inner hnd) (n : Nat) (hn : n∈R.rows) :
    0<R.den n := by
  unfold RandomPivotRows.den
  rw [nsum_mul]
  exact Nat.mul_pos (R.lawPos n (List.mem_range.mp hn)) (by decide)

noncomputable def RandomPivotRows.strict (R : RandomPivotRows xs coords inner hnd) : Prop :=
  ratioStrict R.rows R.w R.num R.den

theorem RandomPivotRows.choose (R : RandomPivotRows xs coords inner hnd)
    (H : R.strict) :
    ∃ n<prodNat inner, ∃ j∈R.choices n,
      0<R.w n ∧ 0<R.law n j ∧
      actualPivotCharge xs coords inner hnd n (R.block n j) (R.value n j)<2 := by
  have hx : nsum (fun n=>ratioClearedWeight R.rows R.w R.den n*R.den n) R.rows =
      ratioCommon R.rows R.den*nsum R.w R.rows := by
    rw [←nsum_mul_left]
    unfold nsum
    apply congrArg List.sum
    apply List.map_congr_left
    intro n hn
    rw [ratioClearedWeight_mul _ _ _ n hn,Nat.mul_comm]
  unfold RandomPivotRows.strict ratioStrict ratioSum at H
  rw [←hx] at H
  obtain ⟨n,hn,hw,hstrict⟩:=weighted_strict_witness _ _ _ _ H
  have hw' : 0<R.w n := by
    by_cases hz : R.w n=0
    · simp [ratioClearedWeight,hz] at hw
    · omega
  have hlocal : nsum (fun j=>R.law n j * actualPivotCharge xs coords inner hnd n (R.block n j) (R.value n j))
       (R.choices n) < nsum (fun j=>R.law n j*2) (R.choices n) := hstrict
  obtain ⟨j,hj,hjpos,hc⟩:=weighted_strict_witness _ _ _ _ hlocal
  exact ⟨n,List.mem_range.mp hn,j,hj,hw',hjpos,hc⟩

/-- The genuine normalized joint average over inner residues and pivot
choices supplies an actual successful choice. Per-row denominators
may vary, but are cleared exactly against the same base inner measure. -/
def RandomPivotCutObligation (cut : Nat) : Prop :=
  ∀ xs : List Class,Legal xs →
    ∀ coords inner : List Nat,∀ ha : ExactCutAxes xs cut coords inner,
      ∃ R : RandomPivotRows xs coords inner ha.1,R.strict

theorem original_from_random_pivot_cut29 (H : RandomPivotCutObligation 29) :
    ∀ xs : List Class,Legal xs→¬IntCover xs := by
  intro xs hl
  obtain ⟨coords,inner,ha⟩:=ActualAxes.legal_actual_crt_axes xs hl 29
  obtain ⟨R,hr⟩:=H xs hl coords inner ha
  obtain ⟨n,hn,j,_,hw,_,hc⟩:=R.choose hr
  exact actual_pivot_excludes xs coords inner 29 n ha (R.support n hn hw) (R.block n j) (R.value n j) hc

#print axioms RandomPivotRows.choose
#print axioms original_from_random_pivot_cut29
#print axioms pivot_choice_survives
#print axioms actual_pivot_excludes
#print axioms original_from_pivot_average_cut29
#print axioms pivot_residual_rank
#print axioms pivot_extend_survivor
#print axioms pivot_critical_survives
end EP273.CliqueLLL
