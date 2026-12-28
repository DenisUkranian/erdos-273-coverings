import SignedComputedRow
namespace EP273.SignedComputedRows
open EP273.SignedComputedRow EP273.SignedRawStateBound EP273.SignedRawLeaf EP273.SignedDirectState EP273.SignedFoldedGuard EP273.SignedFoldedVector EP273.SignedFoldedFiber EP273.SignedStateProjection EP273.RootSmoothReflection EP273.WidePackedProjection
set_option autoImplicit false
set_option maxHeartbeats 0
structure RowSpec where
  d : Nat
  top : Nat
  second : Nat
  rep : Nat
def compute (Q packed:Nat) (ts:List STerm) (r:RowSpec) : EP273.SignedDirectState.Row :=
  computedRow Q packed r.d ts r.top r.second r.rep
def check (Q packed:Nat) (ts:List STerm) (r:RowSpec) : Bool :=
  computedOK Q packed r.d ts r.top r.second r.rep
def computedRows (Q packed:Nat) (ts:List STerm) (rs:List RowSpec) : List EP273.SignedDirectState.Row :=
  rs.map (compute Q packed ts)
theorem computed_rows_checked (Q mask packed:Nat) (ts:List STerm) (rs:List RowSpec)
    (hp:encode H mask=packed) (as:List Cylinder) (qss:List (List (Option Cylinder))) (hr:replay as qss initial=some ts)
    (h:rs.all (check Q packed ts)=true) :
    (computedRows Q packed ts rs).all (rowOK Q packed ts)=true := by
  apply List.all_eq_true.mpr
  intro w hw
  obtain ⟨r,hrw,rfl⟩:=List.mem_map.mp hw
  exact computed_row_checked Q mask packed r.d ts r.top r.second r.rep hp as qss hr
    (List.all_eq_true.mp h r hrw)
end EP273.SignedComputedRows
#print axioms EP273.SignedComputedRows.computed_rows_checked
