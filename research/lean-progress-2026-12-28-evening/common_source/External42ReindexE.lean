import External42SourceMap

/-! Exact reindexing of the original source map into the complete
retained-E destination scalar recurrence. The source map may be sparse;
absent keys are represented by zero, with unique-key rounding. -/
namespace EP273.External42ReindexE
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
set_option autoImplicit false

theorem div_predecessor (n m e : Nat) (h : m*(e+1)=n) :
    n%(e+1)=0 ∧ m=n/(e+1) := by
  rw [←h,Nat.mul_mod_left,Nat.mul_div_cancel _ (by omega)]
  exact ⟨rfl,rfl⟩

theorem product_predecessor (n e : Nat) (h : n%(e+1)=0) :
    (n/(e+1))*(e+1)=n := by
  have hh:=Nat.div_add_mod n (e+1)
  rw [h,Nat.add_zero,Nat.mul_comm] at hh
  exact hh

theorem rawAtom_nondiv (xs : Sparse) (dest : PriorKey) (q c e j : Nat)
    (h : dest.N%(e+1)≠0) : rawAtom xs dest q c e j=0 := by
  unfold rawAtom
  apply Eq.trans (b:=wt xs (fun _=>0)) _ (wt_zero xs)
  apply wt_congr
  intro x hx
  apply if_neg
  intro he
  have hh : x.1.N*(e+1)=dest.N:=congrArg PriorKey.N he
  exact h (div_predecessor dest.N x.1.N e hh).1

theorem rawAtom_E_zero (xs : Sparse) (N s i q c e : Nat)
    (hU : Unique xs) (hV : ∀ x∈xs,KeyValid x.1) (hN : N%(e+1)=0) :
    rawAtom xs (ekey N s i) q c e 0=
      roundedProduct (weight xs (ekey (N/(e+1)) s i))
        (lowerAnnulus q c 1000 (2^52) e) (2^52) := by
  unfold rawAtom
  let f:=fun w=>roundedProduct w (lowerAnnulus q c 1000 (2^52) e) (2^52)
  change _=f (weight xs (ekey (N/(e+1)) s i))
  rw [←unique_round_lookup xs (ekey (N/(e+1)) s i) f hU (by simp [f,roundedProduct])]
  apply wt_congr
  intro x hx
  have h : nextKey 15015 240000 q e 0 x.1=ekey N s i ↔
      x.1=ekey (N/(e+1)) s i := by
    constructor
    · intro he
      have hh : x.1.N*(e+1)=N := congrArg PriorKey.N he
      have hn:=(div_predecessor N x.1.N e hh).2
      have hv : x.1.v=(ekey (N/(e+1)) s i).v := by
        have h':=congrArg PriorKey.v he
        cases hk : x.1.v with
        | exact v=>
          have hcut: v≤240000 := by
            have hv := (hV x hx).2.2
            rw [hk] at hv
            exact hv.1
          simpa [nextKey,advanceKey,hk,hcut,ekey] using h'
        | residue r=>
          simp [nextKey,advanceKey,hk,ekey] at h'
      cases hkey : x.1 with
      | mk n v =>
        rw [hkey] at hn hv
        simp only [ekey,PriorKey.mk.injEq] at hn hv ⊢
        exact ⟨hn,hv⟩
    · intro he
      have hcut : decode s i≤240000 := by
        have hv:=(hV x hx).2.2
        rw [he] at hv
        exact hv.1
      rw [he]
      simp [nextKey,advanceKey,ekey,hcut,product_predecessor N e hN]
  by_cases he : x.1=ekey (N/(e+1)) s i
  · rw [if_pos (h.mpr he),if_pos he]
  · rw [if_neg (fun hh=>he (h.mp hh)),if_neg he]

theorem E_preimage_iff (k : PriorKey) (N s i q e j r : Nat)
    (hv : KeyValid k) (hN : N%(e+1)=0)
    (hq : 31≤q) (hj : 0<j) (hu : Nat.gcd q W=1)
    (hi : i<lanes) (hr : r<lanes) (hm : (unitAt r*q^j)%W=unitAt i) :
    nextKey W 240000 q e j k=ekey N s i ↔
      (k=ekey (N/(e+1)) 0 r ∧ unitAt r*q^j≤240000 ∧ slot (unitAt r*q^j)=s) := by
  constructor
  · intro h
    have hn : k.N=N/(e+1):=(div_predecessor N k.N e (congrArg PriorKey.N h)).2
    cases hk : k.v with
    | residue v=>
      have h':=congrArg PriorKey.v h
      simp [nextKey,advanceKey,hk,ekey] at h'
    | exact v=>
      have hvalid:=hv.2.2
      rw [hk] at hvalid
      obtain ⟨hs0,hl,he⟩:=valid_ekey_decode k.N v hvalid
      have kEq : k=ekey k.N (slot v) (lane v) := by
        rw [he]
        cases k
        simp_all
      rw [kEq] at h
      have geom:=ekey_route_positive k.N (slot v) (lane v) q e j hq hj hl
      by_cases hh : decode (slot v) (lane v)*q^j≤240000
      · rw [if_pos hh] at geom
        obtain ⟨hs,he⟩:=geom
        rw [he] at h
        have equal : unitAt (lane v)*q^j=decode s i := DivKey.exact.inj (congrArg PriorKey.v h)
        have hmod : decode s i%W=unitAt i := by
          unfold decode
          rw [Nat.mul_add_mod,Nat.mod_eq_of_lt (show unitAt i<W from Nat.mod_lt _ (by decide))]
        have hSlot : slot (decode s i)=s := by
          have hh : unitAt i<W:=Nat.mod_lt _ (by decide)
          unfold decode slot
          rw [Nat.mul_comm W s]
          exact (Nat.div_eq_iff (by decide : 0<W)).2 (by omega)
        have heq:=source_unique (q^j) i (lane v) r
          (Nat.gcd_pow_left_of_gcd_eq_one hu) hl hr (by rw [equal,hmod]) hm
        rw [kEq,hs,heq,hn]
        refine ⟨rfl,?_,?_⟩
        · rw [hs,heq] at hh
          simpa [decode] using hh
        · rw [←heq,equal,hSlot]
      · rw [if_neg hh] at geom
        rw [geom] at h
        have h':=congrArg PriorKey.v h
        cases h'
  · rintro ⟨h,hmass,hslot⟩
    rw [h]
    have hdec : decode 0 r*q^j≤240000 := by simpa [decode] using hmass
    have geom:=ekey_route_positive (N/(e+1)) 0 r q e j hq hj hr
    rw [if_pos hdec] at geom
    rw [geom.2,product_predecessor N e hN]
    have hdiv:=Nat.div_add_mod (unitAt r*q^j) W
    change W*(slot (unitAt r*q^j))+(unitAt r*q^j)%W=unitAt r*q^j at hdiv
    rw [hslot,hm] at hdiv
    unfold ekey decode
    rw [hdiv]

/-- Positive-power E source formula: exactly the conditioned single
slot-zero preimage, or zero if no retained source maps here. -/
theorem rawAtom_E_positive (xs : Sparse) (N s i q c e j r : Nat)
    (hU : Unique xs) (hV : ∀ x∈xs,KeyValid x.1) (hN : N%(e+1)=0)
    (hq : 31≤q) (hj : 0<j) (hu : Nat.gcd q W=1)
    (hi : i<lanes) (hr : r<lanes) (hm : (unitAt r*q^j)%W=unitAt i) :
    rawAtom xs (ekey N s i) q c e j=
       if unitAt r*q^j≤240000 ∧ slot (unitAt r*q^j)=s then
         roundedProduct (weight xs (ekey (N/(e+1)) 0 r))
           (lowerAnnulus q c 1000 (2^52) e) (2^52) else 0 := by
  unfold rawAtom
  by_cases h : unitAt r*q^j≤240000 ∧ slot (unitAt r*q^j)=s
  · rw [if_pos h]
    let f:=fun w=>roundedProduct w (lowerAnnulus q c 1000 (2^52) e) (2^52)
    change _=f (weight xs (ekey (N/(e+1)) 0 r))
    rw [←unique_round_lookup xs (ekey (N/(e+1)) 0 r) f hU (by simp [f,roundedProduct])]
    apply wt_congr
    intro x hx
    have hh:=E_preimage_iff x.1 N s i q e j r (hV x hx) hN hq hj hu hi hr hm
    change (nextKey 15015 240000 q e j x.1=ekey N s i ↔ _) at hh
    by_cases he : x.1=ekey (N/(e+1)) 0 r
    · rw [if_pos (hh.mpr ⟨he,h.1,h.2⟩),if_pos he]
    · rw [if_neg (fun h'=>he (hh.mp h').1),if_neg he]
  · rw [if_neg h]
    apply Eq.trans (b:=wt xs (fun _=>0)) _ (wt_zero xs)
    apply wt_congr
    intro x hx
    have hh:=E_preimage_iff x.1 N s i q e j r (hV x hx) hN hq hj hu hi hr hm
    change (nextKey 15015 240000 q e j x.1=ekey N s i ↔ _) at hh
    rw [if_neg (fun he=>h (hh.mp he).2)]

theorem scalar_E_atom (old : Nat→PackedRow) (xs : Sparse) (N s i q c e j : Nat)
    (hRep : PackedRep old xs) (hU : Unique xs) (hV : ∀ x∈xs,KeyValid x.1)
    (hN : N%(e+1)=0) (hq : 31≤q) (hu : Nat.gcd q W=1)
    (hs : s<16) (hi : i<lanes) :
    scalar_E (old (N/(e+1))) (lowerAnnulus q c 1000 (2^52) e) q j s i=
      rawAtom xs (ekey N s i) q c e j := by
  unfold scalar_E
  by_cases hj : j=0
  · subst j
    rw [if_pos rfl,rawAtom_E_zero xs N s i q c e hU hV hN]
    unfold sE
    rw [(hRep (N/(e+1))).2.2.2 s hs i hi]
  · rw [if_neg hj]
    obtain ⟨r,hr,hm,_⟩:=wheelMultiply_digit 0 128 (q^j) i (by decide) hi
      (Nat.gcd_pow_left_of_gcd_eq_one hu)
    rw [preSum_single q j i r _ hi hr hu hm,
      rawAtom_E_positive xs N s i q c e j r hU hV hN hq (by omega) hu hi hr hm]
    unfold sE
    rw [(hRep (N/(e+1))).2.2.2 0 (by decide) r hr]

/-- Every E lane produced by packed stage equals the exact original
sparse-map accumulation, including absent and invalid target keys. -/
theorem packed_E_equiv (old : Nat→PackedRow) (xs : Sparse) (q c N s i : Nat)
    (hRep : PackedRep old xs) (hU : Unique xs) (hV : ∀ x∈xs,KeyValid x.1)
    (hOK : ∀ n,EP273.PackedStageAuto.SourceOK (old n)) (hq : 31≤q)
    (hu : Nat.gcd q W=1)
    (hA : ∀ e∈[0,1,2,3],lowerAnnulus q c 1000 (2^52) e≤2^52)
    (hs : s<16) (hi : i<lanes) :
    digit ((stageRow old q c N).E s) 128 i=
      weight (extStep xs 15015 240000 q c 1000 (2^52) 2048) (ekey N s i) := by
  rw [stage_scalar_E old q c N s i hOK hu hA hs hi,step_raw_atoms]
  unfold stageScalarE
  change _=if N≤2048 then _ else 0
  by_cases hN : N≤2048
  · rw [if_pos hN]
    apply wt_congr
    intro e he
    by_cases hh : N%(e+1)=0
    · rw [if_pos ⟨hh,hN⟩]
      apply wt_congr
      intro j hj
      exact scalar_E_atom old xs N s i q c e j hRep hU hV hh hq hu hs hi
    · rw [if_neg (fun h=>hh h.1)]
      symm
      apply Eq.trans (b:=wt (List.range (e+1)) (fun _=>0)) _ (wt_zero _)
      apply wt_congr
      intro j hj
      exact rawAtom_nondiv xs (ekey N s i) q c e j hh
  · rw [if_neg hN]
    apply Eq.trans (b:=wt [0,1,2,3] (fun _=>0)) _ (wt_zero _)
    apply wt_congr
    intro e he
    rw [if_neg (fun h=>hN h.2)]

#print axioms scalar_E_atom
#print axioms packed_E_equiv
#print axioms rawAtom_nondiv
#print axioms rawAtom_E_zero
#print axioms E_preimage_iff
#print axioms rawAtom_E_positive
end EP273.External42ReindexE
