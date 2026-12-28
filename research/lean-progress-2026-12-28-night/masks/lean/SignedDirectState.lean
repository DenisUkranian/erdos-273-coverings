import SignedFoldedGuard
import ActualSmoothTree
namespace EP273.SignedDirectState
open EP273.SignedFoldedGuard EP273.SignedFoldedVector EP273.SignedFoldedFast EP273.SignedFoldedFiber EP273.SignedStateProjection EP273.SignedFiberCheck EP273.RootSmoothReflection EP273.RootProjectionCRT EP273.Reduction EP273.FiniteFiberCounts EP273.WidePackedProjection EP273.DeepCheckedCharges EP273.PeriodicProjectionRatio EP273.WideNodeProfile EP273.ActualSmoothTree
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
structure Row where
  d : Nat
  z : Nat
  top : Nat
  second : Nat
  rep : Nat
def rowOK (Q packed:Nat) (ts:List STerm) (w:Row) : Bool :=
  vectorGuardOK Q packed w.d ts w.z w.top w.second w.rep
def exact (w:Row) (r:Nat) : Nat := w.z/B^r%B
def pairOf (a:Cylinder) : Nat×Nat := (a.m,a.r)
def wholeClasses (core:List (Nat×Nat)) (as:List Cylinder) : List (Nat×Nat) := core++as.map pairOf
def liveOK (Q packed count:Nat) (ts:List STerm) : Bool :=
  ts.all (fun t=>decide (valid t.c∧foldShape Q t.c.m 1)) &&
  decide (evalGroup (prepareGroup Q packed 1 ts) 0=Int.ofNat count)

theorem signed_actual_projection (Q L mask d r:Nat) (core:List (Nat×Nat)) (as:List Cylinder)
    (hm:mask=liveMask 720 core)
    (hcore:∀a∈core,a.1∈EP273.CoreTraceBinding.coreMods∧a.2<a.1)
    (hdiv:∀a∈wholeClasses core as,a.1∣L)
    (hvalid:∀a∈as,valid a) : actualFiber Q mask d r as=classCount Q L d r (alive (wholeClasses core as)) := by
  unfold actualFiber classCount
  apply congrArg (count (List.range Q))
  funext x
  rw [alive_period L (wholeClasses core as) hdiv x]
  have hcoreLive:=live_core_eq core hcore x
  have h1:EP273.RootGroupUnion.live mask x= !(core.any (fun a=>decide (x%a.1=a.2))):=by
    rw [hm,hcoreLive]
    unfold EP273.PeriodicOrbitDensity.covered
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    constructor <;> rintro ⟨a,ha,hv⟩
    · exact ⟨a,ha,by simpa [EP273.PeriodicOrbitDensity.hit,Nat.mod_eq_of_lt (hcore a ha).2] using hv⟩
    · exact ⟨a,ha,by simpa [EP273.PeriodicOrbitDensity.hit,Nat.mod_eq_of_lt (hcore a ha).2] using hv⟩
  unfold fiber baseLive hit alive wholeClasses
  change ((EP273.RootGroupUnion.live mask x&&decide (x%d=r))&& !(as.any (fun q=>decide (x%q.m=q.r)))) = (decide (x%d=r)&& !((core++as.map pairOf).any (fun a=>decide (x%a.1=a.2))))
  rw [h1,List.any_append,List.any_map]
  simp only [Function.comp_def,pairOf]
  cases a:core.any (fun a=>decide (x%a.1=a.2)) <;> cases b:as.any (fun q=>decide (x%q.m=q.r)) <;> cases c:decide (x%d=r) <;> rfl

theorem row_semantic (Q L mask packed:Nat) (core:List (Nat×Nat)) (as:List Cylinder)
    (ts:List STerm) (qss:List (List (Option Cylinder))) (w:Row)
    (hm:mask=liveMask 720 core) (hcore:∀a∈core,a.1∈EP273.CoreTraceBinding.coreMods∧a.2<a.1)
    (hdiv:∀a∈wholeClasses core as,a.1∣L) (hvalid:∀a∈as,valid a)
    (hp:encode H mask=packed) (hr:replay as qss initial=some ts) (h:rowOK Q packed ts w=true) :
    0<w.d∧w.d∣Q∧w.rep<w.d∧w.second≤w.top∧
    (∀r<w.d,classCount Q L w.d r (alive (wholeClasses core as))≤w.top)∧
    (∀r<w.d,r≠w.rep→classCount Q L w.d r (alive (wholeClasses core as))≤w.second)∧
    ∀r<w.d,exact w r=classCount Q L w.d r (alive (wholeClasses core as)) := by
  have hh:=vectorGuardOK_sound Q mask packed w.d ts w.z w.top w.second w.rep hp h as qss hr
  have h0:=h
  simp only [rowOK,vectorGuardOK,shapeOK,upperOK,Bool.and_eq_true,decide_eq_true_eq] at h0
  refine ⟨h0.1.1.1.1,h0.1.1.1.2.1,h0.2.1.1,h0.2.1.2,?_,?_,?_⟩
  · intro r hr0
    rw [←signed_actual_projection Q L mask w.d r core as hm hcore hdiv hvalid]
    exact (hh.1 r hr0).1
  · intro r hr0 hn
    rw [←signed_actual_projection Q L mask w.d r core as hm hcore hdiv hvalid]
    exact (hh.1 r hr0).2 hn
  · intro r hr0
    rw [←signed_actual_projection Q L mask w.d r core as hm hcore hdiv hvalid]
    exact hh.2 r hr0

theorem live_semantic (Q L mask packed count:Nat) (core:List (Nat×Nat)) (as:List Cylinder)
    (ts:List STerm) (qss:List (List (Option Cylinder)))
    (hm:mask=liveMask 720 core) (hcore:∀a∈core,a.1∈EP273.CoreTraceBinding.coreMods∧a.2<a.1)
    (hdiv:∀a∈wholeClasses core as,a.1∣L) (hvalid:∀a∈as,valid a)
    (hp:encode H mask=packed) (hr:replay as qss initial=some ts) (h:liveOK Q packed count ts=true) :
    EP273.FiniteFiberCounts.count (List.range Q) (EP273.PeriodicProjectionRatio.live L (alive (wholeClasses core as)))=count := by
  simp only [liveOK,Bool.and_eq_true,decide_eq_true_eq] at h
  have hs:∀t∈ts,valid t.c∧foldShape Q t.c.m 1:=fun t ht=>of_decide_eq_true (List.all_eq_true.mp h.1 t ht)
  have hh:=h.2
  rw [evalGroup_eq Q mask packed 1 0 ts hp,foldedSigned_sound Q mask 1 0 ts (by decide) (by decide) hs,
      EP273.SignedCylinderExpansion.signedCount_eq_pointwise,pointwise_replay (List.range Q) mask ⟨1,0⟩ as qss ts hr] at hh
  have he:=Int.ofNat.inj hh
  have hv:=signed_actual_projection Q L mask 1 0 core as hm hcore hdiv hvalid
  change EP273.FiniteFiberCounts.count (List.range Q) (fun x=>fiber mask ⟨1,0⟩ x&& !(as.any (fun q=>hit q x)))=_ at hv
  rw [hv] at he
  simpa [classCount,Nat.mod_one] using he
end EP273.SignedDirectState
#print axioms EP273.SignedDirectState.row_semantic
#print axioms EP273.SignedDirectState.live_semantic
