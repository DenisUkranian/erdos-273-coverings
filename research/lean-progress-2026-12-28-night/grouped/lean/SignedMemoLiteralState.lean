import SignedMemoState
import SignedCompressedLiteralState
namespace EP273.SignedMemoLiteralState
open EP273.SignedMemoVector EP273.SignedCompressedLiteralState EP273.SignedComputedRows EP273.SignedRawStateBound EP273.SignedRawLeaf EP273.SignedDirectState EP273.SignedStateProjection EP273.SignedFoldedGuard EP273.SignedFoldedVector EP273.RootSmoothReflection EP273.WidePackedProjection EP273.Reduction
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def rows (Q:Nat) (table:Array Entry) (d:Data) : List EP273.SignedDirectState.Row :=
  d.literalRows++cachedRows Q table d.terms d.rowSpecs

def state (Q:Nat) (table:Array Entry) (core:List (Nat×Nat)) (d:Data) : State :=
  stateOf d.L core d.chosen (rows Q table d) d.live

def checkState (Q packed:Nat) (table:Array Entry) (core:List (Nat×Nat)) (d:Data) : Bool :=
  decide (0<d.L ∧ d.L∣Q) &&
  (wholeClasses core d.chosen).all (fun a=>decide (0<a.1∧a.1∣d.L∧a.2<a.1)) &&
  decide (replay d.chosen d.meets initial=some d.terms) &&
  d.literalRows.all (rowOK Q packed d.terms) &&
  cachedRowsOK Q packed table d.terms d.rowSpecs &&
  liveOK Q packed d.live d.terms

theorem state_sound (Q mask packed:Nat) (table:Array Entry) (core:List (Nat×Nat)) (d:Data)
    (hm:mask=liveMask 720 core)
    (hcore:∀a∈core,a.1∈EP273.CoreTraceBinding.coreMods∧a.2<a.1)
    (hp:encode H mask=packed) (ht:tableOK packed table=true)
    (hc:checkState Q packed table core d=true) : semantic Q (state Q table core d) := by
  simp only [checkState,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨hL,hLQ⟩,hclasses⟩,hreplay⟩,hliteral⟩,hrows⟩,hlive⟩:=hc
  have hcs : ∀a∈wholeClasses core d.chosen,0<a.1∧a.1∣d.L∧a.2<a.1 := by
    intro a ha
    exact of_decide_eq_true (List.all_eq_true.mp hclasses a ha)
  have hrows':(rows Q table d).all (rowOK Q packed d.terms)=true := by
    unfold rows
    simp only [List.all_append,hliteral,Bool.true_and]
    exact cached_rows_sound Q mask packed table d.terms d.rowSpecs d.chosen d.meets ht hp hreplay hrows
  exact signed_state_semantic Q d.L mask packed d.live core d.chosen d.terms d.meets
    (rows Q table d) hm hcore hL hLQ hcs hp hreplay hrows' hlive

theorem all_states_sound (Q mask packed:Nat) (table:Array Entry) (core:List (Nat×Nat))
    (ds:Nat→Data) (ids:List Nat)
    (hm:mask=liveMask 720 core)
    (hcore:∀a∈core,a.1∈EP273.CoreTraceBinding.coreMods∧a.2<a.1)
    (hp:encode H mask=packed) (ht:tableOK packed table=true)
    (checks:ids.all (fun n=>checkState Q packed table core (ds n))=true) :
    ∀n∈ids,semantic Q (state Q table core (ds n)) := by
  intro n hn
  exact state_sound Q mask packed table core (ds n) hm hcore hp ht
    (List.all_eq_true.mp checks n hn)
end EP273.SignedMemoLiteralState
#print axioms EP273.SignedMemoLiteralState.state_sound
#print axioms EP273.SignedMemoLiteralState.all_states_sound
