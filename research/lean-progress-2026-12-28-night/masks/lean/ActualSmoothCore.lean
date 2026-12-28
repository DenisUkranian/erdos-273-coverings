import SmoothEligibilityBridge
import RootGroupUnion
namespace EP273.ActualSmoothRoot
open EP273.RootSmoothReflection EP273.RootPureInventory EP273.RootGroupUnion EP273.SmoothEligibilityBridge EP273.FiniteLowArithmetic EP273.FiniteFiberCounts EP273.Reduction
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
abbrev Actual := Nat×Nat

def actualOK (P : Nat) (a : Actual) : Prop :=
  ∃ n, a.1=2*n ∧ 1<n ∧ a.2<a.1 ∧ H.lcm a.1∣P ∧ a.1∉core ∧ PrimeN (a.1+1) ∧
    ∀ q,PrimeN q→q∣a.1→q∈([2,3,5,7]:List Nat)

theorem smooth_four (m n : Nat) (hm:m=2*n) (hn:0<n)
    (hs:∀q,PrimeN q→q∣m→q∈([2,3,5,7]:List Nat)) :
    ∃ u v a b,n=2^u*3^v*(5^a*7^b) := by
  obtain ⟨es,hlen,he⟩:=smooth_factor_vector [2,3,5,7] n hn (by simp) (smooth_n_from_even m n hm hs)
  cases es with
  | nil=>simp at hlen
  | cons u es=>
    cases es with
    | nil=>simp at hlen
    | cons v es=>
      cases es with
      | nil=>simp at hlen
      | cons a es=>
        cases es with
        | nil=>simp at hlen
        | cons b es=>
          cases es with
          | nil=>exact ⟨u,v,a,b,by simpa [nprod,Nat.mul_assoc] using he.symm⟩
          | cons c es=>simp at hlen

def actualEvent (x : Nat) (a : Actual) : Bool := decide (x%a.1=a.2)
def actualResidual (P mask : Nat) (xs : List Actual) : Nat :=
  count (List.range P) (fun x=>live mask x&& !(xs.any (actualEvent x)))

end EP273.ActualSmoothRoot
