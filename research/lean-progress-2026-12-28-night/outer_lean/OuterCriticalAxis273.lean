import OuterOptimalInnerBudget273

namespace EP273.CliqueLLL
open EP273.Reduction
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedVariables false

/-- An event is live precisely when each of its literal coordinate
gates contains some real atom. Dead rectangles can never cover a real
assignment. -/
def eventLive (L : LiteralEvents) (e : Nat) : Bool :=
  (L.support e).all (fun p=>(L.realAtoms p).any (localGate L e p))

def clearAtom (L : LiteralEvents) (events : List Nat) (p y : Nat) : Bool :=
  events.all (fun e=> !(eventLive L e && (L.support e).contains p && localGate L e p y))

def criticalAxis (L : LiteralEvents) (events : List Nat) (p : Nat) : Prop :=
  ¬ ∃ y∈L.realAtoms p, clearAtom L events p y=true

/-- If no pure axis is empty, and at most one axis is critical,
then mixed rectangles of rank at least two cannot cover. This counts
distinct coordinates, not labels or multiplicity. -/
theorem at_most_one_critical_survives (L : LiteralEvents) (events : List Nat)
    (hreal : ∀ p∈L.space.coords, ∃ y, y∈L.realAtoms p)
    (hrank : ∀ e∈events, 2≤(L.support e).length ∧ (L.support e).Nodup)
    (hone : ∀ p∈L.space.coords,∀ q∈L.space.coords,
      criticalAxis L events p → criticalAxis L events q → p=q) :
    ∃ x : Assignment, (∀ p∈L.space.coords,x p∈L.realAtoms p) ∧
      avoidGate L events x=true := by
  classical
  have hall : ∀ p∈L.space.coords, ∃ y∈L.realAtoms p,
      (¬criticalAxis L events p → clearAtom L events p y=true) := by
    intro p hp
    by_cases hc : criticalAxis L events p
    · obtain ⟨y,hy⟩ := hreal p hp
      exact ⟨y,hy,fun hn=>False.elim (hn hc)⟩
    · have he : ∃ y∈L.realAtoms p,clearAtom L events p y=true := by
        exact Classical.byContradiction hc
      obtain ⟨y,hy,hc'⟩ := he
      exact ⟨y,hy,fun _=>hc'⟩
  let x : Assignment := fun p=>if hp:p∈L.space.coords then Classical.choose (hall p hp) else 0
  have hx : ∀ p∈L.space.coords,x p∈L.realAtoms p := by
    intro p hp
    simp only [x,dif_pos hp]
    exact (Classical.choose_spec (hall p hp)).1
  have hclear : ∀ p∈L.space.coords,¬criticalAxis L events p → clearAtom L events p (x p)=true := by
    intro p hp hc
    simp only [x,dif_pos hp]
    exact (Classical.choose_spec (hall p hp)).2 hc
  refine ⟨x,hx,?_⟩
  apply List.all_eq_true.mpr
  intro e he
  by_cases hhit : eventGate L e x=true
  · exfalso
    have hlive : eventLive L e=true := by
      apply List.all_eq_true.mpr
      intro p hp
      exact List.any_eq_true.mpr ⟨x p,hx p (L.supportCoords e p hp),
        List.all_eq_true.mp hhit p hp⟩
    have hcrit : ∀ p∈L.support e,criticalAxis L events p := by
      intro p hp
      apply Classical.byContradiction
      intro hc
      have H := List.all_eq_true.mp (hclear p (L.supportCoords e p hp) hc) e he
      have hlocal := List.all_eq_true.mp hhit p hp
      simp [hlive,hlocal] at H
      exact H hp
    obtain ⟨hl,hnd⟩ := hrank e he
    cases hs : L.support e with
    | nil => simp [hs] at hl
    | cons p rest =>
      cases ht : rest with
      | nil => simp [hs,ht] at hl
      | cons q tail =>
        have hp : p∈L.support e := by simp [hs]
        have hq : q∈L.support e := by simp [hs,ht]
        have hpq : p≠q := by
          intro heq
          simp [hs,ht,heq] at hnd
        exact hpq (hone p (L.supportCoords e p hp) q (L.supportCoords e q hq) (hcrit p hp) (hcrit q hq))
  · cases hb:eventGate L e x <;> simp [hb] at hhit ⊢

/-- Integer charge 2 for a pure-empty axis, 1 for a nonempty critical
axis and 0 otherwise. Thus charge 2 is a necessary condition for
coverage, without any assumptions about relative event weights. -/
noncomputable def criticalCharge (L : LiteralEvents) (events : List Nat) (p : Nat) : Nat := by
  classical
  exact if L.realAtoms p=[] then 2 else if criticalAxis L events p then 1 else 0

theorem critical_charge_survives (L : LiteralEvents) (events : List Nat)
    (hrank : ∀ e∈events, 2≤(L.support e).length ∧ (L.support e).Nodup)
    (H : nsum (criticalCharge L events) L.space.coords<2) :
    ∃ x : Assignment,(∀ p∈L.space.coords,x p∈L.realAtoms p) ∧ avoidGate L events x=true := by
  classical
  have hbound : ∀ p∈L.space.coords, criticalCharge L events p<2 := by
    intro p hp
    exact Nat.lt_of_le_of_lt (nsum_term_le _ _ _ hp) H
  have hnonempty : ∀ p∈L.space.coords,L.realAtoms p≠[] := by
    intro p hp he
    have hh := hbound p hp
    simp [criticalCharge,he] at hh
  apply at_most_one_critical_survives L events ?_ hrank ?_
  · intro p hp
    cases he:L.realAtoms p with
    | nil => exact False.elim (hnonempty p hp he)
    | cons y ys => exact ⟨y,by simp [he]⟩
  · intro p hp q hq hc hc'
    apply Classical.byContradiction
    intro hne
    have hs := nsum_subset_le (criticalCharge L events) [p,q] L.space.coords
      (by simp [hne]) (by intro r hr; simp at hr; rcases hr with he|he <;> subst r <;> assumption)
    have he : criticalCharge L events p=1 := by simp [criticalCharge,hnonempty p hp,hc]
    have he' : criticalCharge L events q=1 := by simp [criticalCharge,hnonempty q hq,hc']
    simp [nsum,he,he'] at hs
    unfold nsum at H
    omega

theorem critical_literal_decode (xs : List Class) (L : LiteralEvents) (events : List Nat)
    (dim : Nat→Nat) (fixed : List (Nat×Nat))
    (C : CanonicalProjectionInventory xs L events dim fixed)
    (hCRT : CoordinateOK (L.space.coords.map dim++fixed.map Prod.fst))
    (hfixed : ∀ t∈fixed,t.2<t.1)
    (hreal : ∀ p∈L.space.coords,∀ y∈L.realAtoms p,y<dim p)
    (x : Assignment) (hav:avoidGate L events x=true)
    (hx : ∀ p∈L.space.coords,x p∈L.realAtoms p) :
    ∃ n : Nat,∀ a∈xs,¬Hits a n := by
  classical
  let slots := (L.space.coords.map (fun p=>(dim p,x p)))++fixed
  have hslots : ∀ t∈slots,t.2<t.1 := by
    intro t ht
    rcases List.mem_append.mp ht with ht|ht
    · obtain ⟨p,hp,he⟩:=List.mem_map.mp ht
      rw [←he]
      exact hreal p hp (x p) (hx p hp)
    · exact hfixed t ht
  have hCRT' : CoordinateOK (slots.map Prod.fst) := by
    simpa [slots,List.map_map,Function.comp_def] using hCRT
  obtain ⟨n,_,hn⟩:=crt_list (slots.map Prod.fst) (slots.map Prod.snd) hCRT' (slots_residueVector slots hslots)
  have hdecode:=slots_decode_member slots n hn
  have houter : ∀ p∈L.space.coords,n%dim p=x p := by
    intro p hp
    exact hdecode (dim p,x p) (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨p,hp,rfl⟩)))
  have hinner : ∀ t∈fixed,n%t.1=t.2 := fun t ht=>hdecode t (List.mem_append.mpr (Or.inr ht))
  refine ⟨n,?_⟩
  intro a ha hh
  have hc : fixedCompatible a fixed := by
    intro t ht
    rw [←hinner t ht]
    unfold projectionDiv
    rw [Nat.mod_mod_of_dvd n (Nat.gcd_dvd_right _ _)]
    exact hits_divisor a n _ (Nat.gcd_dvd_left _ _) hh
  cases hs:projectionSupport L dim a with
  | nil=>exact C.zeroAvoid a ha hc hs
  | cons p tail=>
    cases tail with
    | nil=>
      have hp0 : p∈projectionSupport L dim a := by rw [hs];simp
      have hp : p∈L.space.coords := (projectionSupport_mem _ _ _ _).mp hp0 |>.1
      have hbad:=C.pureAvoid a ha hc p hs (x p) (hx p hp)
      apply hbad
      rw [←houter p hp]
      unfold projectionDiv
      rw [Nat.mod_mod_of_dvd n (Nat.gcd_dvd_right _ _)]
      exact hits_divisor a n _ (Nat.gcd_dvd_left _ _) hh
    | cons q more=>
      have hl:2≤(projectionSupport L dim a).length := by simp [hs]
      obtain ⟨e,he,hea⟩:=C.mixedPresent a ha hc hl
      have hHit : eventGate L e x=true := by
        apply List.all_eq_true.mpr
        intro r hr
        have hr':=L.supportCoords e r hr
        have hmod : x r%projectionDiv (C.labelClass e) (dim r) =
            (C.labelClass e).residue%projectionDiv (C.labelClass e) (dim r) := by
          rw [hea,←houter r hr']
          unfold projectionDiv
          rw [Nat.mod_mod_of_dvd n (Nat.gcd_dvd_right _ _)]
          exact hits_divisor a n _ (Nat.gcd_dvd_left _ _) hh
        simp [localGate,List.contains_iff_mem,hx r hr',C.exactCylinder e r hr (x r) (hx r hr'),hmod]
      have hcontra := (List.all_eq_true.mp hav) e he
      simp [hHit] at hcontra



/-- Lift the critical-axis test to actual projected classes. Every mixed
support is produced from original classes, hence its rank is at least2. -/
theorem critical_actual_excludes (xs : List Class) (coords inner : List Nat)
    (cut n : Nat) (ha : ExactCutAxes xs cut coords inner)
    (havoid : ∀ a∈xs,a.modulus∣prodNat inner→¬Hits a n)
    (H : let fixed:=innerPointSlots inner n
         let L:=actualLiteralEvents xs coords (fun d=>d) fixed (fun _ _=>1) ha.1
           (prod_pos _ _ (by intro p hp; change 0<nsum (fun _=>1) (p::actualPureAtoms xs coords (fun d=>d) fixed p); simp [nsum]; omega))
         nsum (criticalCharge L (actualMixedEvents xs coords (fun d=>d) fixed)) coords<2) :
    ¬ IntCover xs := by
  let fixed:=innerPointSlots inner n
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
  have hb : ∀ p∈L.space.coords,∀ y∈L.realAtoms p,y<p := by
    intro p hp y hy
    exact actualPureAtoms_bound _ _ _ _ _ _ hy
  have hrank : ∀ e∈E,2≤(L.support e).length ∧ (L.support e).Nodup := by
    intro e he
    refine ⟨?_,canonical_support_nodup xs L E (fun d=>d) fixed C e⟩
    have h := (List.mem_filter.mp he).2
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    exact h.2
  obtain ⟨x,hx,hav⟩:=critical_charge_survives L E hrank H
  obtain ⟨m,hm'⟩:=critical_literal_decode xs L E (fun d=>d) fixed C hcrt hf hb x hav hx
  intro hc
  obtain ⟨a,ha',hh⟩:=int_to_nat_cover xs hc m
  exact hm' a ha' hh

/-- Exact critical charge on an actual inner residue. The finite product
has a dummy only to make coordinate mass positive even on pure-empty
axes. The dummy is NEVER selected as a surviving real atom. -/
noncomputable def criticalPointCharge (xs : List Class) (coords inner : List Nat)
    (hnd : coords.Nodup) (n : Nat) : Nat :=
  let fixed := innerPointSlots inner n
  let L := actualLiteralEvents xs coords (fun d=>d) fixed (fun _ _=>1) hnd
    (prod_pos _ _ (by intro p hp; change 0<nsum (fun _=>1) (p::actualPureAtoms xs coords (fun d=>d) fixed p); simp [nsum]; omega))
  nsum (criticalCharge L (actualMixedEvents xs coords (fun d=>d) fixed)) coords

theorem critical_average_excludes (xs : List Class) (coords inner : List Nat)
    (cut : Nat) (ha : ExactCutAxes xs cut coords inner) (w : Nat→Nat)
    (hsupport : ∀ n<prodNat inner,0<w n→
      ∀ a∈xs, a.modulus∣prodNat inner→¬Hits a n)
    (H : nsum (fun n=>w n*criticalPointCharge xs coords inner ha.1 n) (List.range (prodNat inner)) <
      nsum (fun n=>w n*2) (List.range (prodNat inner))) : ¬IntCover xs := by
  obtain ⟨n,hn,hw,hc⟩ := weighted_strict_witness _ _ _ _ H
  exact critical_actual_excludes xs coords inner cut n ha (hsupport n (List.mem_range.mp hn) hw) hc

/-- A separate, strictly sufficient weighted route to the original
problem. The mean critical charge must be <2 using genuine inner
weights. A proof of this *unrestricted* numeric estimate remains
open; positive restricted concentrated-regime bounds do not supply it. -/
def CriticalAverageCutObligation (cut : Nat) : Prop :=
  ∀ xs : List Class,Legal xs →
    ∀ coords inner : List Nat, ∀ ha : ExactCutAxes xs cut coords inner,
      ∃ w : Nat→Nat,
        (∀ n<prodNat inner,0<w n→∀ a∈xs,a.modulus∣prodNat inner→¬Hits a n) ∧
        nsum (fun n=>w n*criticalPointCharge xs coords inner ha.1 n) (List.range (prodNat inner)) <
        nsum (fun n=>w n*2) (List.range (prodNat inner))

theorem original_from_critical_average_cut29 (H : CriticalAverageCutObligation 29) :
    ∀ xs : List Class,Legal xs→¬IntCover xs := by
  intro xs hl
  obtain ⟨coords,inner,ha⟩:=ActualAxes.legal_actual_crt_axes xs hl 29
  obtain ⟨w,hs,havg⟩:=H xs hl coords inner ha
  exact critical_average_excludes xs coords inner 29 ha w hs havg

/-- Restrict the real domains to the positive-cap atoms (or any chosen
subsets). This never enlarges a gate along a surviving real point. -/
def restrictRealDomains (L : LiteralEvents) (keep : Nat→Nat→Bool) : LiteralEvents :=
  { L with
    realAtoms := fun p => (L.realAtoms p).filter (keep p)
    realSubset := fun p y hy=>L.realSubset p y (List.mem_filter.mp hy).1 }

theorem restricted_real_subset (L : LiteralEvents) (keep : Nat→Nat→Bool)
    (p y : Nat) (hy : y∈(restrictRealDomains L keep).realAtoms p) : y∈L.realAtoms p :=
  (List.mem_filter.mp hy).1

theorem restricted_avoid_original (L : LiteralEvents) (keep : Nat→Nat→Bool)
    (events : List Nat) (x : Assignment)
    (hx : ∀ p∈L.space.coords,x p∈(restrictRealDomains L keep).realAtoms p)
    (hav : avoidGate (restrictRealDomains L keep) events x=true) :
    avoidGate L events x=true := by
  apply List.all_eq_true.mpr
  intro e he
  have hsame : eventGate L e x=eventGate (restrictRealDomains L keep) e x := by
    unfold eventGate gateOver
    change (L.support e).all (fun p=>localGate L e p (x p)) =
      (L.support e).all (fun p=>localGate (restrictRealDomains L keep) e p (x p))
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    have hlocal : ∀ p∈L.support e, localGate L e p (x p)=
        localGate (restrictRealDomains L keep) e p (x p) := by
      intro p hp
      have hsub := hx p (L.supportCoords e p hp)
      have horig := restricted_real_subset L keep p (x p) hsub
      unfold localGate
      rw [List.contains_iff_mem.mpr hsub,List.contains_iff_mem.mpr horig]
      rfl
    constructor
    · intro H p hp; rw [←hlocal p hp]; exact H p hp
    · intro H p hp; rw [hlocal p hp]; exact H p hp
  rw [hsame]
  exact List.all_eq_true.mp hav e he

/-- A subset critical test is sufficient for the ORIGINAL canonical
projection, even when actual pure points with zero cap were excluded. -/
theorem restricted_critical_survivor (xs : List Class) (L : LiteralEvents)
    (events : List Nat) (dim : Nat→Nat) (fixed : List (Nat×Nat))
    (C : CanonicalProjectionInventory xs L events dim fixed)
    (hCRT : CoordinateOK (L.space.coords.map dim++fixed.map Prod.fst))
    (hfixed : ∀ t∈fixed,t.2<t.1)
    (hreal : ∀ p∈L.space.coords,∀ y∈L.realAtoms p,y<dim p)
    (keep : Nat→Nat→Bool)
    (hrank : ∀ e∈events, 2≤(L.support e).length ∧ (L.support e).Nodup)
    (H : nsum (criticalCharge (restrictRealDomains L keep) events) L.space.coords<2) :
    ∃ n : Nat,∀ a∈xs,¬Hits a n := by
  obtain ⟨x,hx,hav⟩:=critical_charge_survives (restrictRealDomains L keep) events hrank H
  exact critical_literal_decode xs L events dim fixed C hCRT hfixed hreal x
    (restricted_avoid_original L keep events x hx hav)
    (fun p hp=>restricted_real_subset L keep p (x p) (hx p hp))

theorem restricted_critical_actual_excludes (xs : List Class) (coords inner : List Nat)
    (cut n : Nat) (ha : ExactCutAxes xs cut coords inner) (keep : Nat→Nat→Bool)
    (havoid : ∀ a∈xs,a.modulus∣prodNat inner→¬Hits a n)
    (H : let fixed:=innerPointSlots inner n
         let L:=actualLiteralEvents xs coords (fun d=>d) fixed (fun _ _=>1) ha.1
           (prod_pos _ _ (by intro p hp; change 0<nsum (fun _=>1) (p::actualPureAtoms xs coords (fun d=>d) fixed p); simp [nsum]; omega))
         nsum (criticalCharge (restrictRealDomains L keep) (actualMixedEvents xs coords (fun d=>d) fixed)) coords<2) :
    ¬ IntCover xs := by
  let fixed:=innerPointSlots inner n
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
  have hb : ∀ p∈L.space.coords,∀ y∈L.realAtoms p,y<p := by
    intro p hp y hy
    exact actualPureAtoms_bound _ _ _ _ _ _ hy
  have hrank : ∀ e∈E,2≤(L.support e).length ∧ (L.support e).Nodup := by
    intro e he
    refine ⟨?_,canonical_support_nodup xs L E (fun d=>d) fixed C e⟩
    have h := (List.mem_filter.mp he).2
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    exact h.2
  obtain ⟨m,hm'⟩:=restricted_critical_survivor xs L E (fun d=>d) fixed C hcrt hf hb keep hrank H
  intro hc
  obtain ⟨a,ha',hh⟩:=int_to_nat_cover xs hc m
  exact hm' a ha' hh

/-- The weighted cutoff may choose a positive-cap domain independently
at each genuine inner point. The critical predicate is evaluated on that
literal restricted product, not the larger original atom set. -/
noncomputable def restrictedCriticalPointCharge (xs : List Class) (coords inner : List Nat)
    (hnd : coords.Nodup) (keep : Nat→Nat→Bool) (n : Nat) : Nat :=
  let fixed := innerPointSlots inner n
  let L := actualLiteralEvents xs coords (fun d=>d) fixed (fun _ _=>1) hnd
    (prod_pos _ _ (by intro p hp; change 0<nsum (fun _=>1) (p::actualPureAtoms xs coords (fun d=>d) fixed p); simp [nsum]; omega))
  nsum (criticalCharge (restrictRealDomains L keep)
    (actualMixedEvents xs coords (fun d=>d) fixed)) coords

theorem restricted_critical_average_excludes (xs : List Class) (coords inner : List Nat)
    (cut : Nat) (ha : ExactCutAxes xs cut coords inner) (w : Nat→Nat)
    (keep : Nat→Nat→Nat→Bool)
    (hsupport : ∀ n<prodNat inner,0<w n→
      ∀ a∈xs,a.modulus∣prodNat inner→¬Hits a n)
    (H : nsum (fun n=>w n*restrictedCriticalPointCharge xs coords inner ha.1 (keep n) n)
        (List.range (prodNat inner)) <
      nsum (fun n=>w n*2) (List.range (prodNat inner))) : ¬IntCover xs := by
  obtain ⟨n,hn,hw,hc⟩:=weighted_strict_witness _ _ _ _ H
  exact restricted_critical_actual_excludes xs coords inner cut n ha (keep n) (hsupport n (List.mem_range.mp hn) hw) hc

def RestrictedCriticalAverageCutObligation (cut : Nat) : Prop :=
  ∀ xs : List Class,Legal xs →
    ∀ coords inner : List Nat, ∀ ha : ExactCutAxes xs cut coords inner,
      ∃ (w : Nat→Nat) (keep : Nat→Nat→Nat→Bool),
        (∀ n<prodNat inner,0<w n→∀ a∈xs,a.modulus∣prodNat inner→¬Hits a n) ∧
        nsum (fun n=>w n*restrictedCriticalPointCharge xs coords inner ha.1 (keep n) n)
          (List.range (prodNat inner)) <
        nsum (fun n=>w n*2) (List.range (prodNat inner))

theorem original_from_restricted_critical_average_cut29 (H : RestrictedCriticalAverageCutObligation 29) :
    ∀ xs : List Class,Legal xs→¬IntCover xs := by
  intro xs hl
  obtain ⟨coords,inner,ha⟩:=ActualAxes.legal_actual_crt_axes xs hl 29
  obtain ⟨w,keep,hs,havg⟩:=H xs hl coords inner ha
  exact restricted_critical_average_excludes xs coords inner 29 ha w keep hs havg

#print axioms restricted_critical_actual_excludes
#print axioms restricted_critical_average_excludes
#print axioms original_from_restricted_critical_average_cut29
#print axioms restricted_critical_survivor
#print axioms critical_average_excludes
#print axioms original_from_critical_average_cut29
#print axioms at_most_one_critical_survives
#print axioms critical_charge_survives
#print axioms critical_actual_excludes
end EP273.CliqueLLL
