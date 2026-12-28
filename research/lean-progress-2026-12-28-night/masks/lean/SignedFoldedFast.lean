import SignedFoldedFiber
namespace EP273.SignedFoldedFast
open EP273.SignedFoldedFiber EP273.SignedStateProjection EP273.SignedFiberCheck EP273.RootSmoothReflection EP273.RootProjectionCRT EP273.Reduction EP273.WidePackedState EP273.WidePackedProjection
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def packFilter (packed m r:Nat) : Nat := packed &&& packedBlock H (H.gcd m) (r%(H.gcd m))
theorem encode_bits (n mask:Nat) : encode n mask=packBits n mask.testBit := by
  rw [encode_pack]
  unfold packBits bitVal
  rfl
theorem packFilter_eq (mask packed m r:Nat) (hp:encode H mask=packed) :
    encode H (filteredMask mask m r)=packFilter packed m r := by
  have hg:0<H.gcd m:=Nat.gcd_pos_of_pos_left _ (by decide)
  unfold packFilter
  rw [←hp,encode_bits H mask,packedBlock_eq H (H.gcd m) _ hg (Nat.gcd_dvd_left _ _) (Nat.mod_lt _ hg),packBits_and,encode_bits H (filteredMask mask m r)]
  unfold packBits
  apply pack_congr
  intro x hx
  have he:(filteredMask mask m r).testBit x=(mask.testBit x&&decide (x%(H.gcd m)=r%(H.gcd m))):=by
    unfold filteredMask
    rw [Nat.testBit_and]
    have hb:(blockMask H (H.gcd m) (r%(H.gcd m))).testBit x=decide (x%(H.gcd m)=r%(H.gcd m)):=by
      apply Bool.eq_iff_iff.mpr
      rw [blockMask_bit]
      simp [hx,HalfHits,Nat.mod_mod]
    rw [hb]
  rw [he]
def wideDigit (packed d r:Nat) : Nat := (packed%(B^d-1))/B^r%B
theorem wideDigit_eq (mask packed d r:Nat) (hp:encode H mask=packed) (hd:0<d) (hdiv:d∣H) (hr:r<d) :
    wideDigit packed d r=basisCount mask d r := by
  have he:H/d*d=H:=Nat.div_mul_cancel hdiv
  have hn:H/d≤6350400:=Nat.le_trans (Nat.div_le_self _ _) (by decide)
  have hf:=fold_exact (H/d) d mask hn hd
  rw [he,hp] at hf
  unfold wideDigit
  rw [hf]
  unfold foldPacked
  rw [pack_digit d (countLane (H/d) d mask) (fun i hi=>by
    have h:=strideSum_le (H/d) d mask i
    unfold countLane B;omega) r hr]
  exact (basisCount_sound mask d r).symm
structure Prepared where
  g : Nat
  phase : Nat
  h : Nat
  lanes : Nat
  factor : Nat
  sign : Int
def prepare (P packed:Nat) (d:Nat) (t:STerm) : Prepared :=
  ⟨t.c.m.gcd d,t.c.r%(t.c.m.gcd d),H.gcd d,packFilter packed t.c.m t.c.r%(B^(H.gcd d)-1),P/(H.lcm (t.c.m.lcm d)),t.sign⟩
def evalPrepared (a:Prepared) (r:Nat) : Int :=
  if r%a.g=a.phase then a.sign*Int.ofNat ((a.lanes/B^(r%a.h)%B)*a.factor) else 0
def prepareGroup (P packed d:Nat) (ts:List STerm) : List Prepared := ts.map (prepare P packed d)
def evalGroup (ps:List Prepared) (r:Nat) : Int := (ps.map (fun a=>evalPrepared a r)).sum
theorem prepare_correct (P mask packed d r:Nat) (t:STerm) (hp:encode H mask=packed) :
    evalPrepared (prepare P packed d t) r=t.sign*Int.ofNat (foldedTerm P mask t d r) := by
  unfold evalPrepared prepare foldedTerm
  by_cases h:t.c.r%(t.c.m.gcd d)=r%(t.c.m.gcd d)
  · simp only [h,if_pos,eq_comm]
    have hg:0<H.gcd d:=Nat.gcd_pos_of_pos_left _ (by decide)
    have hh:=wideDigit_eq (filteredMask mask t.c.m t.c.r) (packFilter packed t.c.m t.c.r) (H.gcd d) (r%(H.gcd d))
      (packFilter_eq mask packed t.c.m t.c.r hp) hg (Nat.gcd_dvd_left _ _) (Nat.mod_lt _ hg)
    unfold wideDigit at hh
    rw [hh]
  · have h':r%(t.c.m.gcd d)≠t.c.r%(t.c.m.gcd d):=Ne.symm h
    simp [h,h']
theorem evalGroup_eq (P mask packed d r:Nat) (ts:List STerm) (hp:encode H mask=packed) :
    evalGroup (prepareGroup P packed d ts) r=foldedSigned P mask d r ts := by
  unfold evalGroup prepareGroup foldedSigned
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  exact prepare_correct P mask packed d r t hp

instance (P m d:Nat) : Decidable (foldShape P m d) := by unfold foldShape;infer_instance
def groupOK (P packed d:Nat) (ts:List STerm) (top second rep:Nat) : Bool :=
  let ps:=prepareGroup P packed d ts
  decide (0<d∧rep<d∧second≤top) &&
  ts.all (fun t=>decide (valid t.c ∧ foldShape P t.c.m d)) &&
  (List.range d).all (fun r=>decide (0≤evalGroup ps r ∧ evalGroup ps r≤Int.ofNat top ∧ (r≠rep→evalGroup ps r≤Int.ofNat second)))
theorem groupOK_bound (P mask packed d:Nat) (ts:List STerm) (top second rep:Nat)
    (hp:encode H mask=packed) (h:groupOK P packed d ts top second rep=true)
    (as:List Cylinder) (qss:List (List (Option Cylinder))) (hr:replay as qss initial=some ts) :
    ∀r<d,EP273.FiniteFiberCounts.count (List.range P) (fun x=>fiber mask ⟨d,r⟩ x&& !(as.any (fun q=>hit q x)))≤top ∧
      (r≠rep→EP273.FiniteFiberCounts.count (List.range P) (fun x=>fiber mask ⟨d,r⟩ x&& !(as.any (fun q=>hit q x)))≤second) := by
  simp only [groupOK,Bool.and_eq_true,decide_eq_true_eq] at h
  intro r hr0
  have hs:∀t∈ts,valid t.c∧foldShape P t.c.m d:=fun t ht=>of_decide_eq_true (List.all_eq_true.mp h.1.2 t ht)
  have hh:=foldedSigned_sound P mask d r ts h.1.1.1 hr0 hs
  have hv:=of_decide_eq_true (List.all_eq_true.mp h.2 r (List.mem_range.mpr hr0))
  rw [evalGroup_eq P mask packed d r ts hp,hh,EP273.SignedCylinderExpansion.signedCount_eq_pointwise,pointwise_replay (List.range P) mask ⟨d,r⟩ as qss ts hr] at hv
  exact ⟨Int.ofNat_le.mp hv.2.1,fun he=>Int.ofNat_le.mp (hv.2.2 he)⟩
end EP273.SignedFoldedFast
#print axioms EP273.SignedFoldedFast.packFilter_eq
#print axioms EP273.SignedFoldedFast.groupOK_bound
