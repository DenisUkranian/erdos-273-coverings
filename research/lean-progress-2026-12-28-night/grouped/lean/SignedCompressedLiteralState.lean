import SignedCompressedState
namespace EP273.SignedCompressedLiteralState
open EP273.SignedComputedRows EP273.SignedRawStateBound EP273.SignedRawLeaf EP273.SignedDirectState EP273.SignedStateProjection EP273.SignedFoldedGuard EP273.SignedFoldedVector EP273.RootSmoothReflection EP273.WidePackedProjection EP273.Reduction
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
structure Data where
  L : Nat
  chosen : List Cylinder
  meets : List (List (Option Cylinder))
  terms : List STerm
  literalRows : List EP273.SignedDirectState.Row
  rowSpecs : List RowSpec
  live : Nat

def rows (Q packed:Nat) (d:Data) : List EP273.SignedDirectState.Row := d.literalRows++computedRows Q packed d.terms d.rowSpecs

def state (Q packed:Nat) (core:List (Nat×Nat)) (d:Data) : State :=
  stateOf d.L core d.chosen (rows Q packed d) d.live

def checkState (Q packed:Nat) (core:List (Nat×Nat)) (d:Data) : Bool :=
  decide (0<d.L ∧ d.L∣Q) &&
  (wholeClasses core d.chosen).all (fun a=>decide (0<a.1∧a.1∣d.L∧a.2<a.1)) &&
  decide (replay d.chosen d.meets initial=some d.terms) &&
  d.literalRows.all (rowOK Q packed d.terms) &&
  d.rowSpecs.all (SignedComputedRows.check Q packed d.terms) &&
  liveOK Q packed d.live d.terms

theorem state_sound (Q mask packed:Nat) (core:List (Nat×Nat)) (d:Data)
    (hm:mask=liveMask 720 core)
    (hcore:∀a∈core,a.1∈EP273.CoreTraceBinding.coreMods∧a.2<a.1)
    (hp:encode H mask=packed)
    (hc:checkState Q packed core d=true) : semantic Q (state Q packed core d) := by
  simp only [checkState,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨hL,hLQ⟩,hclasses⟩,hreplay⟩,hliteral⟩,hrows⟩,hlive⟩:=hc
  have hcs : ∀a∈wholeClasses core d.chosen,0<a.1∧a.1∣d.L∧a.2<a.1 := by
    intro a ha
    exact of_decide_eq_true (List.all_eq_true.mp hclasses a ha)
  have hrows':(rows Q packed d).all (rowOK Q packed d.terms)=true := by
    unfold rows
    simp only [List.all_append,hliteral,Bool.true_and]
    exact computed_rows_checked Q mask packed d.terms d.rowSpecs hp d.chosen d.meets hreplay hrows
  exact signed_state_semantic Q d.L mask packed d.live core d.chosen d.terms d.meets
    (rows Q packed d) hm hcore hL hLQ hcs hp hreplay hrows' hlive

theorem all_states_sound (Q mask packed:Nat) (core:List (Nat×Nat))
    (ds:Nat→Data) (ids:List Nat)
    (hm:mask=liveMask 720 core)
    (hcore:∀a∈core,a.1∈EP273.CoreTraceBinding.coreMods∧a.2<a.1)
    (hp:encode H mask=packed)
    (checks:ids.all (fun n=>checkState Q packed core (ds n))=true) :
    ∀n∈ids,semantic Q (state Q packed core (ds n)) := by
  intro n hn
  exact state_sound Q mask packed core (ds n) hm hcore hp
    (List.all_eq_true.mp checks n hn)
end EP273.SignedCompressedLiteralState
#print axioms EP273.SignedCompressedLiteralState.state_sound
#print axioms EP273.SignedCompressedLiteralState.all_states_sound
