import External42ReindexE

/-! Exact D-side source reindexing. The source candidate list has one
residue key plus the disjoint sixteen quotient E slots (slot0 only on
overflow). Unique-candidate and unique-source proofs ensure each
round is applied once before collisions. -/
namespace EP273.External42ReindexD
open EP273.ConditionalHinge
open EP273.PrefixCore
open EP273.PrefixRecurrence
open EP273.PrefixStepReplay
open EP273.External42Steps
open EP273.PrefixAssembly
open EP273.PackedLanes
open EP273.CRTWheelPacked
open EP273.SlotRouting
open EP273.PackedRowTransport
open EP273.PackedLawRow
open EP273.PackedStageSound
open EP273.External42PackedBridge
open EP273.PackedStageScalar
open EP273.External42SourceMap
open EP273.External42MassInvariant
open EP273.External42ReindexE
set_option autoImplicit false

def sourceSlots (q j r : Nat) : List Nat :=
  (List.range 16).filter (fun s=>decide (s≠0∨240000<unitAt r*q^j))

def dpre (n q j r : Nat) : List PriorKey :=
  dkey n r::(sourceSlots q j r).map (fun s=>ekey n s r)

theorem decode_slot (s i : Nat) : slot (decode s i)=s := by
  have hR : unitAt i<W:=Nat.mod_lt _ (by decide)
  unfold decode slot
  rw [Nat.mul_comm W s]
  exact (Nat.div_eq_iff (by decide : 0<W)).2 (by omega)

theorem ekey_slot_inj (n r s t : Nat) (h : ekey n s r=ekey n t r) : s=t := by
  have hh : decode s r=decode t r := DivKey.exact.inj (congrArg PriorKey.v h)
  have he:=congrArg slot hh
  rwa [decode_slot,decode_slot] at he

theorem nodup_map_inj {α β : Type} (xs : List α) (f : α→β)
    (h : xs.Nodup) (hf : ∀ x y,f x=f y→x=y) : (xs.map f).Nodup := by
  induction xs with
  | nil=>simp
  | cons x xs ih=>
    rw [List.nodup_cons] at h
    simp only [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih h.2⟩
    intro hm
    obtain ⟨y,hy,he⟩:=List.mem_map.mp hm
    exact h.1 (hf y x he ▸ hy)

theorem dpre_unique (n q j r : Nat) : (dpre n q j r).Nodup := by
  unfold dpre
  rw [List.nodup_cons]
  refine ⟨?_,nodup_map_inj _ _ (List.Nodup.sublist List.filter_sublist List.nodup_range)
    (fun x y=>ekey_slot_inj n r x y)⟩
  · intro hm
    obtain ⟨s,hs,he⟩:=List.mem_map.mp hm
    have hh:=congrArg PriorKey.v he
    cases hh

theorem slot_mem (q j r s : Nat) :
    s∈sourceSlots q j r ↔ s<16 ∧ (s≠0∨240000<unitAt r*q^j) := by
  unfold sourceSlots
  rw [List.mem_filter,List.mem_range]
  simp

theorem D_preimage_iff (k : PriorKey) (N i q e j r : Nat)
    (hv : KeyValid k) (hN : N%(e+1)=0)
    (hq : 31≤q) (hj : 0<j) (hu : Nat.gcd q W=1)
    (hi : i<lanes) (hr : r<lanes) (hm : (unitAt r*q^j)%W=unitAt i) :
    nextKey W 240000 q e j k=dkey N i ↔ k∈dpre (N/(e+1)) q j r := by
  constructor
  · intro h
    have hn : k.N=N/(e+1):=(div_predecessor N k.N e (congrArg PriorKey.N h)).2
    cases hk : k.v with
    | residue v=>
      have hvalid:=hv.2.2
      rw [hk] at hvalid
      obtain ⟨hl,he⟩:=valid_dkey_decode k.N v hvalid
      have kEq : k=dkey k.N (indexOf v) := by
        rw [he]
        cases k
        simp_all
      rw [kEq,dkey_route] at h
      have hm' : (unitAt (indexOf v)*q^j)%W=unitAt i :=
        DivKey.residue.inj (congrArg PriorKey.v h)
      have heq:=source_unique (q^j) i (indexOf v) r
        (Nat.gcd_pow_left_of_gcd_eq_one hu) hl hr hm' hm
      rw [kEq,heq,hn]
      exact List.mem_cons_self
    | exact v=>
      have hvalid:=hv.2.2
      rw [hk] at hvalid
      obtain ⟨hslot,hl,he⟩:=valid_ekey_decode k.N v hvalid
      have kEq : k=ekey k.N (slot v) (lane v) := by
        rw [he]
        cases k
        simp_all
      rw [kEq] at h
      have geom:=ekey_route_positive k.N (slot v) (lane v) q e j hq hj hl
      by_cases hh : decode (slot v) (lane v)*q^j≤240000
      · rw [if_pos hh] at geom
        rw [geom.2] at h
        have h':=congrArg PriorKey.v h
        cases h'
      · rw [if_neg hh] at geom
        rw [geom] at h
        have hm' : (unitAt (lane v)*q^j)%W=unitAt i :=
          DivKey.residue.inj (congrArg PriorKey.v h)
        have heq:=source_unique (q^j) i (lane v) r
          (Nat.gcd_pow_left_of_gcd_eq_one hu) hl hr hm' hm
        rw [kEq,hn,heq]
        apply List.mem_cons_of_mem
        apply List.mem_map.mpr
        refine ⟨slot v,(slot_mem q j r (slot v)).mpr ⟨hslot,?_⟩,rfl⟩
        by_cases hs : slot v=0
        · right
          rw [hs,heq] at hh
          have hh' : ¬unitAt r*q^j≤240000 := by simpa [decode] using hh
          omega
        · exact Or.inl hs
  · intro h
    unfold dpre at h
    rw [List.mem_cons] at h
    rcases h with he|he
    · rw [he,dkey_route,product_predecessor N e hN,hm]
      rfl
    · obtain ⟨s,hs,hk⟩:=List.mem_map.mp he
      rw [←hk]
      have hslot:=slot_mem q j r s |>.mp hs
      have hbig : 240000<decode s r*q^j := by
        rcases hslot.2 with hs|ho
        · exact slot_positive_overflow (decode s r) q j hq hj (by rw [decode_slot]; omega)
        · have hle : unitAt r≤decode s r := by unfold decode; omega
          exact Nat.lt_of_lt_of_le ho (Nat.mul_le_mul_right _ hle)
      have geom:=ekey_route_positive (N/(e+1)) s r q e j hq hj hr
      rw [if_neg (by omega : ¬decode s r*q^j≤240000)] at geom
      rw [geom,product_predecessor N e hN,hm]
      rfl

/-- All candidate keys are pairwise distinct. The indicator sum is
exactly one source indicator, not an overlapping cover estimate. -/
theorem candidate_indicator (keys : List PriorKey) (k : PriorKey) (a : Nat)
    (h : keys.Nodup) :
    wt keys (fun t=>if k=t then a else 0)=if k∈keys then a else 0 := by
  by_cases hk : k∈keys
  · rw [if_pos hk]
    have hcon : ∀ t∈keys,(if k=t then a else 0)=(if t=k then a else 0) := by
      intro t ht
      by_cases he : k=t
      · rw [if_pos he,if_pos he.symm]
      · rw [if_neg he,if_neg (fun h=>he h.symm)]
    rw [wt_congr _ _ _ hcon]
    exact wt_one_key _ _ _ h hk
  · rw [if_neg hk]
    apply Eq.trans (b:=wt keys (fun _=>0)) _ (wt_zero _)
    apply wt_congr
    intro t ht
    rw [if_neg (fun h : k=t=>hk (h.symm ▸ ht))]

theorem sourceSlots_eq (q j r : Nat) :
    sourceSlots q j r=(if 240000<unitAt r*q^j then [0] else [])++List.range' 1 15 := by
  unfold sourceSlots
  rw [show List.range 16=0::List.range' 1 15 from by decide,List.filter_cons]
  have ht : (List.range' 1 15).filter (fun s=>decide (s≠0∨240000<unitAt r*q^j))
      =List.range' 1 15 := by
    apply List.filter_eq_self.mpr
    intro s hs
    have hh:=List.mem_range'_1.mp hs
    exact decide_eq_true (Or.inl (by omega))
  rw [ht]
  by_cases h : 240000<unitAt r*q^j <;> simp [h]

theorem wt_append_local {α : Type} (xs ys : List α) (f : α→Nat) :
    wt (xs++ys) f=wt xs f+wt ys f := by
  induction xs with
  | nil=>simp [wt]
  | cons x xs ih=>simp [wt,ih,Nat.add_assoc]

theorem dpre_expand (n q j r : Nat) (F : PriorKey→Nat) :
    wt (dpre n q j r) F=
      F (dkey n r)+(if 240000<unitAt r*q^j then F (ekey n 0 r) else 0)+
      wt (List.range' 1 15) (fun s=>F (ekey n s r)) := by
  unfold dpre
  rw [sourceSlots_eq,List.map_append]
  simp only [wt,wt_append_local,wt_map]
  by_cases h : 240000<unitAt r*q^j <;> simp [h,wt,Nat.add_assoc]

theorem rawAtom_D_positive (xs : Sparse) (N i q c e j r : Nat)
    (hU : Unique xs) (hV : ∀ x∈xs,KeyValid x.1) (hN : N%(e+1)=0)
    (hq : 31≤q) (hj : 0<j) (hu : Nat.gcd q W=1)
    (hi : i<lanes) (hr : r<lanes) (hm : (unitAt r*q^j)%W=unitAt i) :
    rawAtom xs (dkey N i) q c e j=
      wt (dpre (N/(e+1)) q j r)
        (fun k=>roundedProduct (weight xs k)
          (lowerAnnulus q c 1000 (2^52) e) (2^52)) := by
  unfold rawAtom
  let f:=fun w=>roundedProduct w (lowerAnnulus q c 1000 (2^52) e) (2^52)
  let ks:=dpre (N/(e+1)) q j r
  have hk : ∀ x∈xs,
      (if nextKey 15015 240000 q e j x.1=dkey N i then f x.2 else 0)=
        wt ks (fun k=>if x.1=k then f x.2 else 0) := by
    intro x hx
    rw [candidate_indicator ks x.1 _ (dpre_unique _ _ _ _)]
    have hh:=D_preimage_iff x.1 N i q e j r (hV x hx) hN hq hj hu hi hr hm
    change nextKey 15015 240000 q e j x.1=dkey N i ↔ x.1∈ks at hh
    by_cases he : x.1∈ks
    · rw [if_pos he,if_pos (hh.mpr he)]
    · rw [if_neg he,if_neg (fun h=>he (hh.mp h))]
  change wt xs (fun x=>if nextKey 15015 240000 q e j x.1=dkey N i then f x.2 else 0)=_
  rw [wt_congr _ _ _ hk,wt_swap]
  apply wt_congr
  intro k h
  exact unique_round_lookup xs k f hU (by simp [f,roundedProduct])

theorem rawAtom_D_zero (xs : Sparse) (N i q c e : Nat)
    (hU : Unique xs) (hV : ∀ x∈xs,KeyValid x.1) (hN : N%(e+1)=0) :
    rawAtom xs (dkey N i) q c e 0=
      roundedProduct (weight xs (dkey (N/(e+1)) i))
        (lowerAnnulus q c 1000 (2^52) e) (2^52) := by
  unfold rawAtom
  let f:=fun w=>roundedProduct w (lowerAnnulus q c 1000 (2^52) e) (2^52)
  change _=f (weight xs (dkey (N/(e+1)) i))
  rw [←unique_round_lookup xs (dkey (N/(e+1)) i) f hU (by simp [f,roundedProduct])]
  apply wt_congr
  intro x hx
  have he : nextKey 15015 240000 q e 0 x.1=dkey N i ↔
      x.1=dkey (N/(e+1)) i := by
    constructor
    · intro hh
      have hn:=(div_predecessor N x.1.N e (congrArg PriorKey.N hh)).2
      cases hk : x.1.v with
      | exact v=>
        have hc := (hV x hx).2.2
        rw [hk] at hc
        have hcut:=hc.1
        have h':=congrArg PriorKey.v hh
        simp [nextKey,advanceKey,hk,hcut,dkey] at h'
      | residue v=>
        have hv := (hV x hx).2.2
        rw [hk] at hv
        have hlt : v<15015:=hv.1
        have h':=congrArg PriorKey.v hh
        have hres : v=unitAt i := by
          simpa [nextKey,advanceKey,hk,dkey,Nat.mod_eq_of_lt hlt] using h'
        cases hkey : x.1 with
        | mk n d=>
          rw [hkey] at hn hk
          simp only [dkey,PriorKey.mk.injEq] at hn hk ⊢
          exact ⟨hn,by rw [hk,hres]⟩
    · intro hh
      rw [hh]
      simp [dkey,nextKey,advanceKey,product_predecessor N e hN,Nat.mod_eq_of_lt (show unitAt i<15015 from Nat.mod_lt _ (by decide : 0<W))]
  by_cases hh : x.1=dkey (N/(e+1)) i
  · rw [if_pos hh,if_pos (he.mpr hh)]
  · rw [if_neg hh,if_neg (fun h=>hh (he.mp h))]

theorem scalar_D_atom (old : Nat→PackedRow) (xs : Sparse) (N i q c e j : Nat)
    (hRep : PackedRep old xs) (hU : Unique xs) (hV : ∀ x∈xs,KeyValid x.1)
    (hN : N%(e+1)=0) (hq : 31≤q) (hu : Nat.gcd q W=1)
    (hi : i<lanes) :
    scalar_D (old (N/(e+1))) (lowerAnnulus q c 1000 (2^52) e) q j i=
      rawAtom xs (dkey N i) q c e j := by
  unfold scalar_D
  by_cases hj : j=0
  · subst j
    rw [if_pos rfl,rawAtom_D_zero xs N i q c e hU hV hN]
    unfold sD
    rw [(hRep (N/(e+1))).2.2.1 i hi]
  · rw [if_neg hj]
    obtain ⟨r,hr,hm,_⟩:=wheelMultiply_digit 0 128 (q^j) i (by decide) hi
      (Nat.gcd_pow_left_of_gcd_eq_one hu)
    rw [preSum_single q j i r _ hi hr hu hm,
      rawAtom_D_positive xs N i q c e j r hU hV hN hq (by omega) hu hi hr hm,
      dpre_expand]
    unfold sD sE
    rw [(hRep (N/(e+1))).2.2.1 r hr,(hRep (N/(e+1))).2.2.2 0 (by decide) r hr]
    have hh : wt (List.range' 1 15) (fun s=>roundedProduct
        (digit ((old (N/(e+1))).E s) 128 r)
        (lowerAnnulus q c 1000 (2^52) e) (2^52))=
      wt (List.range' 1 15) (fun s=>roundedProduct
        (weight xs (ekey (N/(e+1)) s r))
        (lowerAnnulus q c 1000 (2^52) e) (2^52)) := by
      apply wt_congr
      intro s hs
      rw [(hRep (N/(e+1))).2.2.2 s (by have hh:=List.mem_range'_1.mp hs; omega) r hr]
    rw [hh]

/-- Every D lane produced by packed stage equals original
sparse-map accumulation. -/
theorem packed_D_equiv (old : Nat→PackedRow) (xs : Sparse) (q c N i : Nat)
    (hRep : PackedRep old xs) (hU : Unique xs) (hV : ∀ x∈xs,KeyValid x.1)
    (hOK : ∀ n,EP273.PackedStageAuto.SourceOK (old n)) (hq : 31≤q)
    (hu : Nat.gcd q W=1)
    (hA : ∀ e∈[0,1,2,3],lowerAnnulus q c 1000 (2^52) e≤2^52)
    (hi : i<lanes) :
    digit (stageRow old q c N).D 128 i=
      weight (extStep xs 15015 240000 q c 1000 (2^52) 2048) (dkey N i) := by
  rw [stage_scalar_D old q c N i hOK hu hA hi,step_raw_atoms]
  unfold stageScalarD
  change _=if N≤2048 then _ else 0
  by_cases hN : N≤2048
  · rw [if_pos hN]
    apply wt_congr
    intro e he
    by_cases hh : N%(e+1)=0
    · rw [if_pos ⟨hh,hN⟩]
      apply wt_congr
      intro j hj
      exact scalar_D_atom old xs N i q c e j hRep hU hV hh hq hu hi
    · rw [if_neg (fun h=>hh h.1)]
      symm
      apply Eq.trans (b:=wt (List.range (e+1)) (fun _=>0)) _ (wt_zero _)
      apply wt_congr
      intro j hj
      exact rawAtom_nondiv xs (dkey N i) q c e j hh
  · rw [if_neg hN]
    apply Eq.trans (b:=wt [0,1,2,3] (fun _=>0)) _ (wt_zero _)
    apply wt_congr
    intro e he
    rw [if_neg (fun h=>hN h.2)]

/-- Complete generic semantic packed implementation of one actual
external42 sparse source stage. The packed law and source law agree on
every retained/overflow key. -/
theorem packed_step_equiv (old : Nat→PackedRow) (xs : Sparse) (q c : Nat)
    (hRep : PackedRep old xs) (hU : Unique xs) (hV : ∀ x∈xs,KeyValid x.1)
    (hOK : ∀ n,EP273.PackedStageAuto.SourceOK (old n)) (hq : 31≤q)
    (hu : Nat.gcd q W=1)
    (hA : ∀ e∈[0,1,2,3],lowerAnnulus q c 1000 (2^52) e≤2^52) :
    PackedRep (stageRow old q c) (extStep xs 15015 240000 q c 1000 (2^52) 2048) := by
  intro N
  have hauto:=EP273.PackedStageAuto.stage_auto old q c N hOK hu hA
  exact ⟨hauto.1,hauto.2.1,
    fun i hi=>packed_D_equiv old xs q c N i hRep hU hV hOK hq hu hA hi,
    fun s hs i hi=>packed_E_equiv old xs q c N s i hRep hU hV hOK hq hu hA hs hi⟩

#print axioms scalar_D_atom
#print axioms packed_D_equiv
#print axioms packed_step_equiv
#print axioms D_preimage_iff
#print axioms dpre_unique
#print axioms rawAtom_D_positive
#print axioms rawAtom_D_zero
end EP273.External42ReindexD
