import SignedMemoVector

namespace EP273.SignedMemoState
open EP273.SignedMemoVector EP273.SignedCompressedState EP273.SignedComputedRows
open EP273.SignedRawStateBound EP273.SignedRawLeaf EP273.SignedDirectState
open EP273.SignedStateProjection EP273.SignedFoldedVector EP273.RootSmoothReflection
open EP273.WidePackedProjection EP273.Reduction
set_option autoImplicit false
set_option maxHeartbeats 0

/-- The data format is unchanged. A shared cache provides rows without
duplicating signed packed arithmetic across nodes. -/
def state (Q:Nat) (table:Array Entry) (core:List (Nat×Nat)) (d:Data) : State :=
  stateOf d.L core d.chosen (cachedRows Q table d.terms d.rowSpecs) d.live

def checkState (Q packed:Nat) (table:Array Entry) (core:List (Nat×Nat)) (d:Data) : Bool :=
  decide (0<d.L ∧ d.L∣Q) &&
  (wholeClasses core d.chosen).all (fun a=>decide (0<a.1∧a.1∣d.L∧a.2<a.1)) &&
  decide (replay d.chosen d.meets initial=some d.terms) &&
  cachedRowsOK Q packed table d.terms d.rowSpecs &&
  liveOK Q packed d.live d.terms

theorem state_sound (Q mask packed:Nat) (table:Array Entry) (core:List (Nat×Nat)) (d:Data)
    (hm:mask=liveMask 720 core)
    (hcore:∀a∈core,a.1∈EP273.CoreTraceBinding.coreMods∧a.2<a.1)
    (hp:encode H mask=packed)
    (ht:tableOK packed table=true)
    (hc:checkState Q packed table core d=true) : semantic Q (state Q table core d) := by
  simp only [checkState,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨hL,hLQ⟩,hclasses⟩,hreplay⟩,hrows⟩,hlive⟩:=hc
  have hcs : ∀a∈wholeClasses core d.chosen,0<a.1∧a.1∣d.L∧a.2<a.1 := by
    intro a ha
    exact of_decide_eq_true (List.all_eq_true.mp hclasses a ha)
  exact signed_state_semantic Q d.L mask packed d.live core d.chosen d.terms d.meets
    (cachedRows Q table d.terms d.rowSpecs) hm hcore hL hLQ hcs hp hreplay
    (cached_rows_sound Q mask packed table d.terms d.rowSpecs d.chosen d.meets ht hp hreplay hrows) hlive

end EP273.SignedMemoState
#print axioms EP273.SignedMemoState.state_sound
