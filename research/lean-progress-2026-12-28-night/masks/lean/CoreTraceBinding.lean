import WideNodeProfile
import MaskPairRowsBase273
namespace EP273.CoreTraceBinding
open EP273.Reduction
def coreMods : List Nat := [4,6,10,12,16,18,30,36,40,60]
structure Row where
  id : Nat
  cs : List (Nat×Nat)
def rowOK (r:Row) : Bool :=
  decide (rowWord r.id=liveMask 720 r.cs) &&
  r.cs.all (fun a=>decide (a.1∈coreMods∧a.2<a.1))
theorem row_sound (r:Row) (h:rowOK r=true) :
    rowWord r.id=liveMask 720 r.cs ∧ ∀a∈r.cs,a.1∈coreMods∧a.2<a.1 := by
  obtain ⟨h1,h2⟩:=Bool.and_eq_true_iff.mp h
  exact ⟨of_decide_eq_true h1,fun a ha=>of_decide_eq_true (List.all_eq_true.mp h2 a ha)⟩
end EP273.CoreTraceBinding
