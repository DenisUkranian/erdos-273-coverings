import PackedLaneVector
namespace EP273.SignedFoldedVector
open EP273.PackedLaneVector EP273.SignedFoldedFast EP273.SignedFoldedFiber EP273.SignedStateProjection EP273.SignedFiberCheck EP273.RootSmoothReflection EP273.RootProjectionCRT EP273.Reduction EP273.FiniteFiberCounts EP273.WidePackedState EP273.WidePackedProjection
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 4000

def packI : Nat→(Nat→Int)→Int
  | 0,_=>0
  | n+1,f=>f 0+Int.ofNat B*packI n (fun i=>f (i+1))
theorem packI_congr (n:Nat) (f g:Nat→Int) (h:∀i<n,f i=g i) : packI n f=packI n g := by
  induction n generalizing f g with
  | zero=>rfl
  | succ n ih=>simp only [packI];rw [h 0 (by omega),ih _ _ (fun i hi=>h (i+1) (by omega))]
theorem packI_zero (n:Nat) : packI n (fun _=>0)=0 := by
  induction n with
  | zero=>rfl
  | succ n ih=>simp [packI,ih]
theorem packI_ofNat (n:Nat) (f:Nat→Nat) : packI n (fun i=>Int.ofNat (f i))=Int.ofNat (pack n f) := by
  induction n generalizing f with
  | zero=>rfl
  | succ n ih=>
    rw [packI,pack,ih]
    change (f 0:Int)+(B:Int)*(pack n (fun i=>f (i+1)):Int)=((f 0+B*pack n (fun i=>f (i+1)):Nat):Int)
    rw [Int.ofNat_add,Int.ofNat_mul]
theorem packI_add (n:Nat) (f g:Nat→Int) : packI n (fun i=>f i+g i)=packI n f+packI n g := by
  induction n generalizing f g with
  | zero=>rfl
  | succ n ih=>simp only [packI,ih,Int.mul_add];omega
theorem packI_scale (n:Nat) (k:Int) (f:Nat→Int) : packI n (fun i=>k*f i)=k*packI n f := by
  induction n generalizing f with
  | zero=>simp [packI]
  | succ n ih=>simp only [packI,ih,Int.mul_add];ac_rfl

def termVector (P packed d:Nat) (t:STerm) : Int :=
  let a:=prepare P packed d t
  let replicated:=a.lanes*((B^d-1)/(B^a.h-1))
  let filtered:=replicated &&& ((B-1)*packedBlock d a.g a.phase)
  a.sign*Int.ofNat (filtered*a.factor)
def groupVector (P packed d:Nat) (ts:List STerm) : Int := (ts.map (termVector P packed d)).sum

theorem termVector_eq (P mask packed d:Nat) (t:STerm) (hp:encode H mask=packed) (hd:0<d) (ht:valid t.c) :
    termVector P packed d t=packI d (fun r=>t.sign*Int.ofNat (foldedTerm P mask t d r)) := by
  let a:=prepare P packed d t
  let g:=t.c.m.gcd d
  let h:=H.gcd d
  let M:=filteredMask mask t.c.m t.c.r
  let f:=fun r=>basisCount M h r
  have hg:0<g:=Nat.gcd_pos_of_pos_right _ hd
  have hh:0<h:=Nat.gcd_pos_of_pos_right _ hd
  have hgD:g∣d:=Nat.gcd_dvd_right _ _
  have hhD:h∣d:=Nat.gcd_dvd_right _ _
  have hhH:h∣H:=Nat.gcd_dvd_left _ _
  have hphase:t.c.r%g<g:=Nat.mod_lt _ hg
  have hbound:∀r<h,f r<B:=by
    intro r hr
    unfold f
    rw [basisCount_sound]
    have hh:=strideSum_le (H/h) h M r
    have hh':H/h≤H:=Nat.div_le_self _ _
    unfold B H at *;omega
  have hlanes:a.lanes=pack h f:=by
    have hp0:=packFilter_eq mask packed t.c.m t.c.r hp
    have he:H/h*h=H:=Nat.div_mul_cancel hhH
    have h0:=fold_exact (H/h) h M (Nat.le_trans (Nat.div_le_self _ _) (by decide)) hh
    rw [he,hp0] at h0
    change packFilter packed t.c.m t.c.r%(B^h-1)=pack h f
    rw [h0]
    unfold foldPacked f
    apply pack_congr;intro r hr
    exact (basisCount_sound M h r).symm
  have hrepl:a.lanes*((B^d-1)/(B^h-1))=pack d (fun r=>f (r%h)):=by rw [hlanes,pack_repeat d h f hh hhD]
  have hmask:=packedBlock_eq d g (t.c.r%g) hg hgD hphase
  have hmask2:pack d (fun r=>f (r%h))&&&((B-1)*packedBlock d g (t.c.r%g))=
      pack d (fun r=>if r%g=t.c.r%g then f (r%h) else 0):=by
    rw [hmask,pack_mask d (fun r=>f (r%h)) (fun r=>decide (r%g=t.c.r%g)) (fun r hr=>hbound _ (Nat.mod_lt _ hh))]
    apply pack_congr;intro r hr;simp
  unfold termVector
  change t.sign*Int.ofNat ((a.lanes*((B^d-1)/(B^h-1))&&&((B-1)*packedBlock d g (t.c.r%g)))*(P/(H.lcm (t.c.m.lcm d))))=_
  rw [hrepl,hmask2,Nat.mul_comm (pack d (fun r=>if r%g=t.c.r%g then f (r%h) else 0)) (P/(H.lcm (t.c.m.lcm d))),←pack_scale,←packI_ofNat,←packI_scale]
  apply packI_congr
  intro r hr
  change t.sign*Int.ofNat ((P/(H.lcm (t.c.m.lcm d)))*(if r%g=t.c.r%g then f (r%h) else 0))=
    t.sign*Int.ofNat (if t.c.r%g=r%g then f (r%h)*(P/(H.lcm (t.c.m.lcm d))) else 0)
  by_cases he:t.c.r%g=r%g
  · rw [if_pos he,if_pos he.symm,Nat.mul_comm]
  · rw [if_neg he,if_neg (Ne.symm he),Nat.mul_zero]

theorem groupVector_eq (P mask packed d:Nat) (ts:List STerm) (hp:encode H mask=packed) (hd:0<d)
    (ht:∀t∈ts,valid t.c) :
    groupVector P packed d ts=packI d (fun r=>foldedSigned P mask d r ts) := by
  induction ts with
  | nil=>exact (packI_zero d).symm
  | cons t ts ih=>
    have h0:=ht t (by simp)
    have h1:=ih (fun t ht0=>ht t (by simp [ht0]))
    unfold groupVector at *
    simp only [List.map_cons,List.sum_cons]
    rw [termVector_eq P mask packed d t hp hd h0,h1,←packI_add]
    apply packI_congr
    intro r hr
    simp [foldedSigned]

theorem fiber_bound (P d r:Nat) (f:Nat→Bool) (hd:0<d) (hdiv:d∣P) (hr:r<d) :
    count (List.range P) (fun x=>decide (x%d=r)&&f x)≤P/d := by
  have h0:=count_mono (List.range P) (fun x=>decide (x%d=r)&&f x) (fun x=>decide (x%d=r)) (by intro x hx h;simp_all)
  have he:count (List.range P) (fun x=>decide (x%d=r))=P/d:=by
    unfold count
    have hp:((List.range P).filter (fun x=>decide (x%d=r))).Perm (strideList (P/d) d r):=by
      apply perm_nodup_same_mem
      · exact List.Nodup.sublist List.filter_sublist List.nodup_range
      · exact strideList_nodup _ _ _ hd
      · intro x
        simp [strideList_mem P d r x hd hdiv hr]
    rw [hp.length_eq]
    simp [strideList]
  rwa [he] at h0

def actualFiber (P mask d r:Nat) (as:List Cylinder) : Nat :=
  count (List.range P) (fun x=>fiber mask ⟨d,r⟩ x&& !(as.any (fun q=>hit q x)))
theorem actualFiber_bound (P mask d r:Nat) (as:List Cylinder) (hd:0<d) (hdiv:d∣P) (hr:r<d) :
    actualFiber P mask d r as≤P/d := by
  have h:=fiber_bound P d r (fun x=>baseLive mask x&& !(as.any (fun q=>hit q x))) hd hdiv hr
  unfold actualFiber fiber hit at *
  have he:(fun x=> (baseLive mask x&&decide (x%d=r))&& !(as.any (fun q=>decide (x%q.m=q.r))))=(fun x=>decide (x%d=r)&&(baseLive mask x&& !(as.any (fun q=>decide (x%q.m=q.r))))) := by
    funext x
    cases a:baseLive mask x <;> cases b:decide (x%d=r) <;> cases c:as.any (fun q=>decide (x%q.m=q.r)) <;> rfl
  rwa [he]

theorem groupVector_actual (P mask packed d:Nat) (ts:List STerm) (hp:encode H mask=packed) (hd:0<d)
    (hs:∀t∈ts,valid t.c∧foldShape P t.c.m d)
    (as:List Cylinder) (qss:List (List (Option Cylinder))) (hr:replay as qss initial=some ts) :
    groupVector P packed d ts=Int.ofNat (pack d (fun r=>actualFiber P mask d r as)) := by
  rw [groupVector_eq P mask packed d ts hp hd (fun t ht=>(hs t ht).1),←packI_ofNat]
  apply packI_congr
  intro r hr0
  rw [foldedSigned_sound P mask d r ts hd hr0 hs,EP273.SignedCylinderExpansion.signedCount_eq_pointwise,
      pointwise_replay (List.range P) mask ⟨d,r⟩ as qss ts hr]
  rfl

def vectorOK (P packed d:Nat) (ts:List STerm) (z:Nat) (top second rep:Nat) : Bool :=
  decide (0<d∧d∣P∧P/d<B∧rep<d∧second≤top) &&
  ts.all (fun t=>decide (valid t.c∧foldShape P t.c.m d)) &&
  decide (groupVector P packed d ts=Int.ofNat z) &&
  (List.range d).all (fun r=>decide (z/B^r%B≤top∧(r≠rep→z/B^r%B≤second)))
theorem vectorOK_sound (P mask packed d:Nat) (ts:List STerm) (z top second rep:Nat)
    (hp:encode H mask=packed) (h:vectorOK P packed d ts z top second rep=true)
    (as:List Cylinder) (qss:List (List (Option Cylinder))) (hr:replay as qss initial=some ts) :
    ∀r<d,actualFiber P mask d r as≤top ∧ (r≠rep→actualFiber P mask d r as≤second) := by
  simp only [vectorOK,Bool.and_eq_true,decide_eq_true_eq] at h
  have ha:=h.1.1.1
  have hshape:∀t∈ts,valid t.c∧foldShape P t.c.m d:=fun t ht=>of_decide_eq_true (List.all_eq_true.mp h.1.1.2 t ht)
  have hh:=groupVector_actual P mask packed d ts hp ha.1 hshape as qss hr
  have hz:z=pack d (fun r=>actualFiber P mask d r as):=Int.ofNat.inj (h.1.2.symm.trans hh)
  intro r hr0
  have hbound:∀r<d,actualFiber P mask d r as<B:=fun r hr=>Nat.lt_of_le_of_lt (actualFiber_bound P mask d r as ha.1 ha.2.1 hr) ha.2.2.1
  have hdg:=pack_digit d (fun r=>actualFiber P mask d r as) hbound r hr0
  have he:=of_decide_eq_true (List.all_eq_true.mp h.2 r (List.mem_range.mpr hr0))
  rwa [hz,hdg] at he
end EP273.SignedFoldedVector
#print axioms EP273.SignedFoldedVector.vectorOK_sound
