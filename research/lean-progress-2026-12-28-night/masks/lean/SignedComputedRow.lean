import SignedRawStateBound
namespace EP273.SignedComputedRow
open EP273.SignedRawStateBound EP273.SignedRawLeaf EP273.SignedDirectState EP273.SignedFoldedGuard EP273.SignedFoldedVector EP273.SignedFoldedFiber EP273.SignedStateProjection EP273.RootSmoothReflection EP273.WidePackedProjection
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def computedRow (Q packed d:Nat) (ts:List STerm) (top second rep:Nat) : EP273.SignedDirectState.Row :=
  ⟨d,(groupVector Q packed d ts).toNat,top,second,rep⟩
def computedOK (Q packed d:Nat) (ts:List STerm) (top second rep:Nat) : Bool :=
  shapeOK Q d ts && upperOK Q d (groupVector Q packed d ts).toNat top second rep
theorem computed_row_checked (Q mask packed d:Nat) (ts:List STerm) (top second rep:Nat)
    (hp:encode H mask=packed) (as:List Cylinder) (qss:List (List (Option Cylinder))) (hr:replay as qss initial=some ts)
    (h:computedOK Q packed d ts top second rep=true) : rowOK Q packed ts (computedRow Q packed d ts top second rep)=true := by
  have hh:=Bool.and_eq_true_iff.mp h
  have hshape:=hh.1
  simp only [shapeOK,Bool.and_eq_true,decide_eq_true_eq] at hshape
  have hs:∀t∈ts,valid t.c∧foldShape Q t.c.m d:=fun t ht=>of_decide_eq_true (List.all_eq_true.mp hshape.2 t ht)
  have hvec:=groupVector_actual Q mask packed d ts hp hshape.1.1 hs as qss hr
  have hEq:groupVector Q packed d ts=Int.ofNat ((groupVector Q packed d ts).toNat):=by rw [hvec];simp
  simp only [rowOK,computedRow,vectorGuardOK,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨hh.1,hEq⟩,hh.2⟩
end EP273.SignedComputedRow
#print axioms EP273.SignedComputedRow.computed_row_checked
