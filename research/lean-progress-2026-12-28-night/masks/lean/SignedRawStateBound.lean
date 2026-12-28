import SignedRawForced
namespace EP273.SignedRawStateBound
open EP273.SignedRawLeaf EP273.SignedDirectState EP273.SignedStateProjection EP273.SignedFoldedVector EP273.RootSmoothReflection EP273.WidePackedProjection EP273.Reduction
set_option autoImplicit false
set_option maxHeartbeats 0
def stateOf (L:Nat) (core:List (Nat×Nat)) (as:List Cylinder) (rows:List EP273.SignedDirectState.Row) (v:Nat) : State :=
  ⟨L,wholeClasses core as,rows,v⟩
theorem signed_state_semantic (Q L mask packed v:Nat) (core:List (Nat×Nat)) (as:List Cylinder)
    (ts:List STerm) (qss:List (List (Option Cylinder))) (rows:List EP273.SignedDirectState.Row)
    (hm:mask=liveMask 720 core) (hcore:∀a∈core,a.1∈EP273.CoreTraceBinding.coreMods∧a.2<a.1)
    (hL:0<L) (hLQ:L∣Q) (hcs:∀a∈wholeClasses core as,0<a.1∧a.1∣L∧a.2<a.1)
    (hp:encode H mask=packed) (hr:replay as qss initial=some ts)
    (hrows:rows.all (rowOK Q packed ts)=true) (hv:liveOK Q packed v ts=true) :
    semantic Q (stateOf L core as rows v) := by
  have hdiv:∀a∈wholeClasses core as,a.1∣L:=fun a ha=>(hcs a ha).2.1
  have hvalid:∀a∈as,valid a:=by
    intro a ha
    have hh:=hcs (pairOf a) (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨a,ha,rfl⟩)))
    exact ⟨hh.1,hh.2.2⟩
  exact ⟨hL,hLQ,hcs,live_semantic Q L mask packed v core as ts qss hm hcore hdiv hvalid hp hr hv,
    fun w hw=>row_semantic Q L mask packed core as ts qss w hm hcore hdiv hvalid hp hr (List.all_eq_true.mp hrows w hw)⟩
end EP273.SignedRawStateBound
#print axioms EP273.SignedRawStateBound.signed_state_semantic
