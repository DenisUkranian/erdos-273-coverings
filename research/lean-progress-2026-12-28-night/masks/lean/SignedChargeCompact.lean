import SignedRawFast
namespace EP273.SignedChargeCompact
open EP273.SignedRawFast EP273.SignedRawLeaf EP273.DeepLeafChecker EP273.DeepInventory EP273.DeepNodePartition EP273.RootSmoothReflection
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
structure Fee where
  depth : Nat
  d : Nat
  value : Nat
  active : Bool
deriving DecidableEq, Repr
def feeOf (s:Spec) (fr:List Info) (i:Nat) (p:Part) : Fee :=
  ⟨depthOf i p,projectionOf p,vOf s fr i p,match p with | .active _=>true | _=>false⟩
def feeCharge (Q:Nat) (states:Nat→EP273.SignedRawLeaf.State) (p:Fee) : Nat :=
  let w:=rowAt Q (states p.depth) p.d
  if p.active then w.top*min p.value T+w.second*(p.value-min p.value T)
  else w.top*p.value
def compactParts (s:Spec) (fr:List Info) (i:Nat) (ps:List Part) : List Fee :=
  (ps.map (feeOf s fr i)).filter (fun p=>p.value != 0)
def compact (s:Spec) (bs:List Bucket) (fr:List Info) (ws0 ws7:List (Nat×Nat)) (i:Nat) : List Fee :=
  compactParts s fr i (descriptors bs ws0 ws7 i)
def compactCost (Q:Nat) (states:Nat→EP273.SignedRawLeaf.State) (ps:List Fee) : Nat :=
  (ps.map (feeCharge Q states)).sum
theorem feeCharge_eq (s:Spec) (fr:List Info) (i:Nat) (states:Nat→EP273.SignedRawLeaf.State) (p:Part) :
  feeCharge s.Q states (feeOf s fr i p)=EP273.SignedRawLeaf.charge s fr i states p := by
  cases p <;> rfl
theorem feeCharge_zero (Q:Nat) (states:Nat→EP273.SignedRawLeaf.State) (p:Fee) (h:p.value=0) :
  feeCharge Q states p=0 := by
  simp [feeCharge,h]
theorem compactParts_cost (s:Spec) (fr:List Info) (i:Nat) (states:Nat→EP273.SignedRawLeaf.State) (ps:List Part) :
  (ps.map (EP273.SignedRawLeaf.charge s fr i states)).sum=compactCost s.Q states (compactParts s fr i ps) := by
  induction ps with
  | nil=>rfl
  | cons p ps ih=>
    by_cases h:(feeOf s fr i p).value=0
    · have hz:=feeCharge_zero s.Q states (feeOf s fr i p) h
      rw [feeCharge_eq] at hz
      simp [compactParts,compactCost,h,hz] at ih ⊢
      exact ih
    · simp [compactParts,compactCost,h] at ih ⊢
      rw [←feeCharge_eq,ih]
theorem baseCost_compact (s:Spec) (bs:List Bucket) (fr:List Info) (ws0 ws7:List (Nat×Nat)) (i:Nat)
    (states:Nat→EP273.SignedRawLeaf.State) : baseCost s bs fr ws0 ws7 i states=compactCost s.Q states (compact s bs fr ws0 ws7 i) :=
  compactParts_cost s fr i states _
#print axioms baseCost_compact
end EP273.SignedChargeCompact
