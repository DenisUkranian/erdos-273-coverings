import SignedLookPart4676
import SignedLookPart4905
import SignedPartitionActual8759
import SignedPartitionActual4786
import SignedPartitionActual8337
import SignedLookPart4906
import SignedPartitionActual10656
import SignedPartitionActual4556
import SignedPartitionActual5029
import SignedPartitionActual4802
import SignedPartitionActual5341
import SignedPartitionActual5322
import SignedLookPart4680
import SignedGroupedSplitActual4770
import SignedGroupedSplitActual10655
import SignedGroupedSplitActual5023
import SignedGroupedSplitActual10576
import SignedGroupedSplitActual4933
import SignedGroupedSplitActual10568
import SignedGroupedAncestorActual5179
import SignedGroupedAncestorDirectActual5020
import SignedGroupedAncestorDirectActual5183
import SignedGroupedSplitActual10654
import SignedGroupedSplitActual5021
import SignedGroupedAncestorDirectActual10670
import SignedGroupedSplitActual4621
import SignedGroupedAncestorDirectActual4230
import SignedGroupedAncestorDirectActual4654
import SignedGroupedAncestorDirectActual5182
import SignedGroupedSplitActual10647
import SignedGroupedAncestorDirectActual4769
import SignedGroupedAncestorDirectActual10661
import SignedGroupedSplitActual5031
import SignedGroupedAncestorDirectActual5037
import SignedPartitionActual4785
import SignedGroupedSplitActual10671
import SignedGroupedAncestorDirectActual10662
import SignedPartitionActual4801
import SignedPartitionActual8411
import SignedPartitionActual8743
import SignedGroupedAncestorDirectActual10669
import SignedPartitionActual4907
import SignedPartitionActual8773
import SignedPartitionActual8304
import SignedPartitionActual8284
import SignedPartitionActual10658
import SignedPartitionActual4682
import SignedPartitionActual10519
import SignedLookPart4687
import SignedLookPart5035
import SignedLookPart10600
import SignedPartitionActual5208
import SignedPartitionActual4883
namespace EP273.AddedActualNightRegistry
open EP273.ActualSmoothRoot EP273.PrimePowerCoordinates EP273.DeepInventoryData26 EP273.Reduction
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def keys : List (Nat×Nat) := [(4770,105400),(10655,99400),(5023,98000),(10576,102400),(4933,105300),(10568,102400),(5179,105500),(5020,98000),(5183,105200),(10654,99400),(5021,98000),(10670,99400),(4621,99000),(4230,101100),(4654,101300),(5182,103400),(10647,100400),(4769,105700),(10661,100400),(5031,98000),(5037,98000),(4785,105800),(10671,100500),(10662,100500),(4801,105800),(8411,103700),(8743,103700),(10669,99400),(4907,101000),(8773,102000),(8304,104000),(8284,104100),(10658,99100),(4682,101800),(10519,101500),(4687,101800),(5035,102800),(10600,103000),(5208,105100),(4883,105000),(10656,98800),(4556,101700),(5029,102800),(4802,105400),(5341,103100),(5322,105100),(4680,101500),(8337,103700),(4906,103700),(8759,103700),(4786,105400),(4905,105400),(4676,101500)]
theorem all_keys (fs:List (Nat×Nat)) (hAxes:GoodAxes fs) (hN:0<axisProd fs)
    (k:Nat) (hP:2*axisProd fs=k*spec.Q) (xs:List Actual)
    (hn:(xs.map Prod.fst).Nodup) (hx:∀a∈xs,actualOK (2*axisProd fs) a)
    (p:Nat×Nat) (hp:p∈keys) :
    2*axisProd fs*p.2≤1000000*actualResidual (2*axisProd fs) (rowWord p.1) xs := by
  simp only [keys,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp
  · subst p; exact EP273.SignedGroupedSplitActual4770.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedGroupedSplitActual10655.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedGroupedSplitActual5023.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedGroupedSplitActual10576.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedGroupedSplitActual4933.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedGroupedSplitActual10568.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedGroupedAncestorActual5179.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedGroupedAncestorDirectActual5020.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedGroupedAncestorDirectActual5183.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedGroupedSplitActual10654.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedGroupedSplitActual5021.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedGroupedAncestorDirectActual10670.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedGroupedSplitActual4621.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedGroupedAncestorDirectActual4230.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedGroupedAncestorDirectActual4654.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedGroupedAncestorDirectActual5182.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedGroupedSplitActual10647.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedGroupedAncestorDirectActual4769.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedGroupedAncestorDirectActual10661.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedGroupedSplitActual5031.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedGroupedAncestorDirectActual5037.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedPartitionActual4785.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedGroupedSplitActual10671.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedGroupedAncestorDirectActual10662.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedPartitionActual4801.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedPartitionActual8411.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedPartitionActual8743.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedGroupedAncestorDirectActual10669.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedPartitionActual4907.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedPartitionActual8773.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedPartitionActual8304.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedPartitionActual8284.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedPartitionActual10658.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedPartitionActual4682.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedPartitionActual10519.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedLookPart4687.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedLookPart5035.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedLookPart10600.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedPartitionActual5208.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedPartitionActual4883.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedPartitionActual10656.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedPartitionActual4556.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedPartitionActual5029.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedPartitionActual4802.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedPartitionActual5341.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedPartitionActual5322.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedLookPart4680.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedPartitionActual8337.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedLookPart4906.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedPartitionActual8759.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedPartitionActual4786.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedLookPart4905.actual fs hAxes hN k hP xs hn hx
  · subst p; exact EP273.SignedLookPart4676.actual fs hAxes hN k hP xs hn hx
theorem count : keys.length=53 := by decide
theorem unique : (keys.map Prod.fst).Nodup := by decide
end EP273.AddedActualNightRegistry
#print axioms EP273.AddedActualNightRegistry.all_keys
