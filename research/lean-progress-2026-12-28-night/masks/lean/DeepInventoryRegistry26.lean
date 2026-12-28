import DeepInfoRefs26_000
import DeepInfoRefs26_001
import DeepInfoRefs26_002
import DeepInfoRefs26_003
import DeepInfoRefs26_004
import DeepInfoRefs26_005
import DeepInfoRefs26_006
import DeepInfoRefs26_007
import DeepInfoRefs26_008
import DeepInfoRefs26_009
import DeepInfoRefs26_010
import DeepInfoRefs26_011
import DeepInfoRefs26_012
import DeepInfoRefs26_013
import DeepInfoRefs26_014
import DeepInfoRefs26_015
import DeepInfoRefs26_016
import DeepInfoRefs26_017
import DeepInfoRefs26_018
import DeepInfoRefs26_019
import DeepInfoRefs26_020
import DeepInfoRefs26_021
import DeepInfoRefs26_022
import DeepInfoRefs26_023
import DeepInfoRefs26_024
import DeepInfoRefs26_025
import DeepInfoRefs26_026
import DeepInfoRefs26_027
import DeepInfoRefs26_028
import DeepInfoRefs26_029
namespace EP273.DeepInventoryRegistry26
open EP273.DeepInventory EP273.DeepInfoRef EP273.DeepInventoryData26 EP273.RootPureInventory EP273.RootPureInventoryData
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def refs : List Ref := EP273.DeepInfoRefs26_000.refs ++ EP273.DeepInfoRefs26_001.refs ++ EP273.DeepInfoRefs26_002.refs ++ EP273.DeepInfoRefs26_003.refs ++ EP273.DeepInfoRefs26_004.refs ++ EP273.DeepInfoRefs26_005.refs ++ EP273.DeepInfoRefs26_006.refs ++ EP273.DeepInfoRefs26_007.refs ++ EP273.DeepInfoRefs26_008.refs ++ EP273.DeepInfoRefs26_009.refs ++ EP273.DeepInfoRefs26_010.refs ++ EP273.DeepInfoRefs26_011.refs ++ EP273.DeepInfoRefs26_012.refs ++ EP273.DeepInfoRefs26_013.refs ++ EP273.DeepInfoRefs26_014.refs ++ EP273.DeepInfoRefs26_015.refs ++ EP273.DeepInfoRefs26_016.refs ++ EP273.DeepInfoRefs26_017.refs ++ EP273.DeepInfoRefs26_018.refs ++ EP273.DeepInfoRefs26_019.refs ++ EP273.DeepInfoRefs26_020.refs ++ EP273.DeepInfoRefs26_021.refs ++ EP273.DeepInfoRefs26_022.refs ++ EP273.DeepInfoRefs26_023.refs ++ EP273.DeepInfoRefs26_024.refs ++ EP273.DeepInfoRefs26_025.refs ++ EP273.DeepInfoRefs26_026.refs ++ EP273.DeepInfoRefs26_027.refs ++ EP273.DeepInfoRefs26_028.refs ++ EP273.DeepInfoRefs26_029.refs
theorem checked : refs.all (refOK buckets frozenInfos)=true := by simp only [refs,List.all_append,EP273.DeepInfoRefs26_000.checked, EP273.DeepInfoRefs26_001.checked, EP273.DeepInfoRefs26_002.checked, EP273.DeepInfoRefs26_003.checked, EP273.DeepInfoRefs26_004.checked, EP273.DeepInfoRefs26_005.checked, EP273.DeepInfoRefs26_006.checked, EP273.DeepInfoRefs26_007.checked, EP273.DeepInfoRefs26_008.checked, EP273.DeepInfoRefs26_009.checked, EP273.DeepInfoRefs26_010.checked, EP273.DeepInfoRefs26_011.checked, EP273.DeepInfoRefs26_012.checked, EP273.DeepInfoRefs26_013.checked, EP273.DeepInfoRefs26_014.checked, EP273.DeepInfoRefs26_015.checked, EP273.DeepInfoRefs26_016.checked, EP273.DeepInfoRefs26_017.checked, EP273.DeepInfoRefs26_018.checked, EP273.DeepInfoRefs26_019.checked, EP273.DeepInfoRefs26_020.checked, EP273.DeepInfoRefs26_021.checked, EP273.DeepInfoRefs26_022.checked, EP273.DeepInfoRefs26_023.checked, EP273.DeepInfoRefs26_024.checked, EP273.DeepInfoRefs26_025.checked, EP273.DeepInfoRefs26_026.checked, EP273.DeepInfoRefs26_027.checked, EP273.DeepInfoRefs26_028.checked, EP273.DeepInfoRefs26_029.checked,Bool.true_and]
theorem ids_exact : refs.map (readM buckets frozenInfos)=labels.map Label.m := by simp only [refs,List.map_append,labels,EP273.DeepInfoRefs26_000.ids, EP273.DeepInfoRefs26_001.ids, EP273.DeepInfoRefs26_002.ids, EP273.DeepInfoRefs26_003.ids, EP273.DeepInfoRefs26_004.ids, EP273.DeepInfoRefs26_005.ids, EP273.DeepInfoRefs26_006.ids, EP273.DeepInfoRefs26_007.ids, EP273.DeepInfoRefs26_008.ids, EP273.DeepInfoRefs26_009.ids, EP273.DeepInfoRefs26_010.ids, EP273.DeepInfoRefs26_011.ids, EP273.DeepInfoRefs26_012.ids, EP273.DeepInfoRefs26_013.ids, EP273.DeepInfoRefs26_014.ids, EP273.DeepInfoRefs26_015.ids, EP273.DeepInfoRefs26_016.ids, EP273.DeepInfoRefs26_017.ids, EP273.DeepInfoRefs26_018.ids, EP273.DeepInfoRefs26_019.ids, EP273.DeepInfoRefs26_020.ids, EP273.DeepInfoRefs26_021.ids, EP273.DeepInfoRefs26_022.ids, EP273.DeepInfoRefs26_023.ids, EP273.DeepInfoRefs26_024.ids, EP273.DeepInfoRefs26_025.ids, EP273.DeepInfoRefs26_026.ids, EP273.DeepInfoRefs26_027.ids, EP273.DeepInfoRefs26_028.ids, EP273.DeepInfoRefs26_029.ids]
theorem all_ids (m:Nat) (h:m∈labels.map Label.m) : ∃ a∈infos,a.m=m := by
  rw [←ids_exact] at h
  exact refs_sound buckets frozenInfos refs checked m h
end EP273.DeepInventoryRegistry26
#print axioms EP273.DeepInventoryRegistry26.all_ids
