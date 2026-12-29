import Baseline96Batch000
import Baseline96Batch001
import Baseline96Batch009
import Baseline96Single10514
import Baseline96Single10517
import Baseline96Single10543
import Baseline96Single4006
import Baseline96Single4073
import Baseline96Single4892
import Baseline96Single4908
import Baseline96Single4954
import Baseline96Single4964
import Baseline96Single4965
import Baseline96Single5025
import Baseline96Single5027
import Baseline96Single5040
import Baseline96Single5484
import SignedB96HeteroPart4961
import SignedB96HeteroPart5032
import SignedB96OrbitMatchPart10513
import SignedB96OrbitMatchPart10660
import SignedB96OrbitMatchPart10673
import SignedB96OrbitMatchPart10678
import SignedB96OrbitMatchPart10680
import SignedB96OrbitMatchPart11013
import SignedB96OrbitMatchPart4253
import SignedB96OrbitMatchPart4254
import SignedB96OrbitMatchPart4393
import SignedB96OrbitMatchPart4557
import SignedB96OrbitMatchPart4575
import SignedB96OrbitMatchPart4581
import SignedB96OrbitMatchPart4584
import SignedB96OrbitMatchPart4589
import SignedB96OrbitMatchPart4618
import SignedB96OrbitMatchPart4619
import SignedB96OrbitMatchPart4639
import SignedB96OrbitMatchPart4643
import SignedB96OrbitMatchPart4653
import SignedB96OrbitMatchPart4661
import SignedB96OrbitMatchPart4664
import SignedB96OrbitMatchPart4675
import SignedB96OrbitMatchPart4825
import SignedB96OrbitMatchPart4826
import SignedB96OrbitMatchPart4827
import SignedB96OrbitMatchPart4877
import SignedB96OrbitMatchPart4878
import SignedB96OrbitMatchPart4879
import SignedB96OrbitMatchPart4941
import SignedB96OrbitMatchPart4942
import SignedB96OrbitMatchPart4943
import SignedB96OrbitMatchPart4959
import SignedB96OrbitMatchPart4960
import SignedB96OrbitMatchPart4962
import SignedB96OrbitMatchPart4963
import SignedB96OrbitMatchPart5014
import SignedB96OrbitMatchPart5024
import SignedB96OrbitMatchPart5026
import SignedB96OrbitMatchPart5030
import SignedB96OrbitMatchPart5034
import SignedB96OrbitMatchPart5036
import SignedB96OrbitMatchPart5045
import SignedB96OrbitMatchPart8193
import SignedB96OrbitMatchPart8285
import SignedB96OrbitMatchPart8305
namespace EP273.BaselineExtraRegistry
open EP273.ActualSmoothRoot EP273.PrimePowerCoordinates EP273.DeepInventoryData26 EP273.Reduction
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def keys : List (Nat×Nat) := [(4005,96000),(4006,96000),(4072,96000),(4073,96000),(4253,96000),(4254,96000),(4393,96000),(4557,96000),(4575,96000),(4581,96000),(4584,96000),(4589,96000),(4618,96000),(4619,96000),(4639,96000),(4643,96000),(4653,96000),(4661,96000),(4664,96000),(4675,96000),(4681,96000),(4825,96000),(4826,96000),(4827,96000),(4877,96000),(4878,96000),(4879,96000),(4891,96000),(4892,96000),(4908,96000),(4909,96000),(4941,96000),(4942,96000),(4943,96000),(4953,96000),(4954,96000),(4959,96000),(4960,96000),(4961,96000),(4962,96000),(4963,96000),(4964,96000),(4965,96000),(5013,96000),(5014,96000),(5022,96000),(5024,96000),(5025,96000),(5026,96000),(5027,96000),(5028,96000),(5030,96000),(5032,96000),(5033,96000),(5034,96000),(5036,96000),(5038,96000),(5040,96000),(5044,96000),(5045,96000),(5248,96000),(5254,96000),(5296,96000),(5454,96000),(5484,96000),(8192,96000),(8193,96000),(8285,96000),(8305,96000),(10513,96000),(10514,96000),(10517,96000),(10543,96000),(10660,96000),(10673,96000),(10678,96000),(10680,96000),(10770,96000),(10783,96000),(11013,96000),(11072,96000)]
theorem all_keys (fs:List (Nat×Nat)) (hAxes:GoodAxes fs) (hN:0<axisProd fs)
    (k:Nat) (hP:2*axisProd fs=k*spec.Q) (xs:List Actual)
    (hn:(xs.map Prod.fst).Nodup) (hx:∀a∈xs,actualOK (2*axisProd fs) a)
    (p:Nat×Nat) (hp:p∈keys) :
    2*axisProd fs*p.2≤1000000*actualResidual (2*axisProd fs) (rowWord p.1) xs := by
  simp only [keys,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp
  · subst p; exact EP273.SignedB96OrbitMatchPart4005.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart4006.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart4072.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart4073.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart4253.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart4254.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart4393.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart4557.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart4575.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart4581.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart4584.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart4589.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart4618.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart4619.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart4639.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart4643.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart4653.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart4661.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart4664.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart4675.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart4681.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart4825.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart4826.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart4827.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart4877.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart4878.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart4879.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart4891.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart4892.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart4908.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart4909.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart4941.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart4942.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart4943.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart4953.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart4954.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart4959.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart4960.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96HeteroPart4961.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart4962.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart4963.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart4964.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart4965.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart5013.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart5014.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart5022.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart5024.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart5025.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart5026.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart5027.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart5028.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart5030.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96HeteroPart5032.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart5033.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart5034.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart5036.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart5038.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart5040.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart5044.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart5045.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart5248.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart5254.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart5296.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart5454.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart5484.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart8192.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart8193.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart8285.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart8305.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart10513.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart10514.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart10517.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart10543.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart10660.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart10673.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart10678.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart10680.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart10770.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart10783.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart11013.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedB96OrbitMatchPart11072.actual fs hAxes hN k hP xs hn hx
theorem count : keys.length=81 := by decide
theorem unique : (keys.map Prod.fst).Nodup := by decide
end EP273.BaselineExtraRegistry
#print axioms EP273.BaselineExtraRegistry.all_keys
