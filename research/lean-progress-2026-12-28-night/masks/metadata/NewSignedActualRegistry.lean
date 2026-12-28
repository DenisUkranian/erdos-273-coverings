import SignedTree4590
import SignedTree4594
import SignedTree4595
import SignedTree4597
import SignedGroupedCompressed4620
import SignedTree4640
import SignedTree4659
import SignedTree4665
import SignedTree4666
import SignedTree4668
import SignedTree4678
import SignedTree4686
import SignedTree4807
import SignedTree4821
import SignedTree4998
import SignedTree5015
import SignedTree5019
import SignedTree5039
import SignedGroupedCompressed5041
import SignedTree5042
import SignedTree5180
import SignedTree5181
import SignedTree5381
import SignedTree5448
import SignedTree5461
import SignedTree8776
import SignedTree8851
import SignedTree8906
import SignedTree9007
import SignedTree9055
import SignedTree10888
import SignedTree10928
import SignedTree10977
import SignedTree11017
namespace EP273.NewSignedActualRegistry
open EP273.ActualSmoothRoot EP273.PrimePowerCoordinates EP273.DeepInventoryData26 EP273.Reduction
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def keys : List (Nat×Nat) := [(4590,100700),(4594,100700),(4595,101000),(4597,101000),(4620,99000),(4640,101300),(4659,101500),(4665,101500),(4666,101500),(4668,101800),(4678,101800),(4686,101800),(4807,105300),(4821,105300),(4998,105100),(5015,101100),(5019,98000),(5039,101100),(5041,101100),(5042,101100),(5180,104100),(5181,101600),(5381,103900),(5448,103900),(5461,103900),(8776,102100),(8851,103000),(8906,102200),(9007,103000),(9055,103000),(10888,103200),(10928,103700),(10977,102700),(11017,102700)]
theorem all_keys (fs:List (Nat×Nat)) (hAxes:GoodAxes fs) (hN:0<axisProd fs)
    (k:Nat) (hP:2*axisProd fs=k*spec.Q) (xs:List Actual)
    (hn:(xs.map Prod.fst).Nodup) (hx:∀a∈xs,actualOK (2*axisProd fs) a)
    (p:Nat×Nat) (hp:p∈keys) :
    2*axisProd fs*p.2≤1000000*actualResidual (2*axisProd fs) (rowWord p.1) xs := by
  simp only [keys,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp
  · subst p;exact EP273.SignedTree4590.actual fs hAxes hN k hP xs hn hx
  · subst p;exact EP273.SignedTree4594.actual fs hAxes hN k hP xs hn hx
  · subst p;exact EP273.SignedTree4595.actual fs hAxes hN k hP xs hn hx
  · subst p;exact EP273.SignedTree4597.actual fs hAxes hN k hP xs hn hx
  · subst p;exact EP273.SignedGroupedCompressed4620.actual fs hAxes hN k hP xs hn hx
  · subst p;exact EP273.SignedTree4640.actual fs hAxes hN k hP xs hn hx
  · subst p;exact EP273.SignedTree4659.actual fs hAxes hN k hP xs hn hx
  · subst p;exact EP273.SignedTree4665.actual fs hAxes hN k hP xs hn hx
  · subst p;exact EP273.SignedTree4666.actual fs hAxes hN k hP xs hn hx
  · subst p;exact EP273.SignedTree4668.actual fs hAxes hN k hP xs hn hx
  · subst p;exact EP273.SignedTree4678.actual fs hAxes hN k hP xs hn hx
  · subst p;exact EP273.SignedTree4686.actual fs hAxes hN k hP xs hn hx
  · subst p;exact EP273.SignedTree4807.actual fs hAxes hN k hP xs hn hx
  · subst p;exact EP273.SignedTree4821.actual fs hAxes hN k hP xs hn hx
  · subst p;exact EP273.SignedTree4998.actual fs hAxes hN k hP xs hn hx
  · subst p;exact EP273.SignedTree5015.actual fs hAxes hN k hP xs hn hx
  · subst p;exact EP273.SignedTree5019.actual fs hAxes hN k hP xs hn hx
  · subst p;exact EP273.SignedTree5039.actual fs hAxes hN k hP xs hn hx
  · subst p;exact EP273.SignedGroupedCompressed5041.actual fs hAxes hN k hP xs hn hx
  · subst p;exact EP273.SignedTree5042.actual fs hAxes hN k hP xs hn hx
  · subst p;exact EP273.SignedTree5180.actual fs hAxes hN k hP xs hn hx
  · subst p;exact EP273.SignedTree5181.actual fs hAxes hN k hP xs hn hx
  · subst p;exact EP273.SignedTree5381.actual fs hAxes hN k hP xs hn hx
  · subst p;exact EP273.SignedTree5448.actual fs hAxes hN k hP xs hn hx
  · subst p;exact EP273.SignedTree5461.actual fs hAxes hN k hP xs hn hx
  · subst p;exact EP273.SignedTree8776.actual fs hAxes hN k hP xs hn hx
  · subst p;exact EP273.SignedTree8851.actual fs hAxes hN k hP xs hn hx
  · subst p;exact EP273.SignedTree8906.actual fs hAxes hN k hP xs hn hx
  · subst p;exact EP273.SignedTree9007.actual fs hAxes hN k hP xs hn hx
  · subst p;exact EP273.SignedTree9055.actual fs hAxes hN k hP xs hn hx
  · subst p;exact EP273.SignedTree10888.actual fs hAxes hN k hP xs hn hx
  · subst p;exact EP273.SignedTree10928.actual fs hAxes hN k hP xs hn hx
  · subst p;exact EP273.SignedTree10977.actual fs hAxes hN k hP xs hn hx
  · subst p;exact EP273.SignedTree11017.actual fs hAxes hN k hP xs hn hx
theorem count : keys.length=34 := by decide
end EP273.NewSignedActualRegistry
#print axioms EP273.NewSignedActualRegistry.all_keys
