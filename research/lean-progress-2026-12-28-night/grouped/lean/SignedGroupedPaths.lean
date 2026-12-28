import SignedGroupedCheck
namespace EP273.SignedGroupedPaths
open EP273.SignedRawLeaf EP273.DeepInventory EP273.SignedGroupedCheck EP273.PrimePowerCoordinates EP273.RootSmoothReflection
set_option autoImplicit false
structure CertifiedState (Q:Nat) where
  state : State
  sound : semantic Q state

def getState {Q:Nat} (fallback:CertifiedState Q) (table:List (CertifiedState Q)) (j:Nat) : State :=
  (table[j]?.getD fallback).state

theorem getState_sound {Q:Nat} (fallback:CertifiedState Q) (table:List (CertifiedState Q)) (j:Nat) :
    semantic Q (getState fallback table j) := (table[j]?.getD fallback).sound

def getPath {Q:Nat} (fallback:CertifiedState Q) (table:List (List (CertifiedState Q))) (n j:Nat) : State :=
  getState fallback (table[n]?.getD []) j

theorem getPath_sound {Q:Nat} (fallback:CertifiedState Q) (table:List (List (CertifiedState Q))) (n j:Nat) :
    semantic Q (getPath fallback table n j) := getState_sound fallback _ _
end EP273.SignedGroupedPaths
#print axioms EP273.SignedGroupedPaths.getPath_sound
