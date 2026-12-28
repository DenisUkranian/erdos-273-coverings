import DeepInventoryBins26Part000
import DeepInventoryBins26Part001
import DeepInventoryBins26Part002
import DeepInventoryBins26Part003
import DeepInventoryBins26Part004
import DeepInventoryBins26Part005
import DeepInventoryBins26Part006
import DeepInventoryBins26Part007
import DeepInventoryFrozen26
namespace EP273.DeepInventoryData26
open EP273.DeepInventory EP273.RootPureInventory EP273.RootPureInventoryData
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def buckets : List Bucket := [b000, b001, b002, b003, b004, b005, b006, b007, b008, b009, b010, b011, b012, b013, b014, b015, b016, b017, b018, b019, b020, b021, b022, b023, b024, b025, b026, b027, b028, b029, b030, b031, b032, b033, b034, b035, b036, b037, b038, b039, b040, b041, b042, b043, b044, b045, b046, b047, b048, b049, b050, b051, b052, b053, b054, b055, b056, b057, b058]
theorem buckets_checked : buckets.all (bucketOK spec)=true := by simp [buckets,b000_ok, b001_ok, b002_ok, b003_ok, b004_ok, b005_ok, b006_ok, b007_ok, b008_ok, b009_ok, b010_ok, b011_ok, b012_ok, b013_ok, b014_ok, b015_ok, b016_ok, b017_ok, b018_ok, b019_ok, b020_ok, b021_ok, b022_ok, b023_ok, b024_ok, b025_ok, b026_ok, b027_ok, b028_ok, b029_ok, b030_ok, b031_ok, b032_ok, b033_ok, b034_ok, b035_ok, b036_ok, b037_ok, b038_ok, b039_ok, b040_ok, b041_ok, b042_ok, b043_ok, b044_ok, b045_ok, b046_ok, b047_ok, b048_ok, b049_ok, b050_ok, b051_ok, b052_ok, b053_ok, b054_ok, b055_ok, b056_ok, b057_ok, b058_ok]
def infos : List Info := allInfos buckets frozenInfos
def defaultInfo : Info := ⟨0,0,0,0,0,0,0,0⟩
theorem b000_mem : b000∈buckets := by simp [buckets]
theorem b001_mem : b001∈buckets := by simp [buckets]
theorem b002_mem : b002∈buckets := by simp [buckets]
theorem b003_mem : b003∈buckets := by simp [buckets]
theorem b004_mem : b004∈buckets := by simp [buckets]
theorem b005_mem : b005∈buckets := by simp [buckets]
theorem b006_mem : b006∈buckets := by simp [buckets]
theorem b007_mem : b007∈buckets := by simp [buckets]
theorem b008_mem : b008∈buckets := by simp [buckets]
theorem b009_mem : b009∈buckets := by simp [buckets]
theorem b010_mem : b010∈buckets := by simp [buckets]
theorem b011_mem : b011∈buckets := by simp [buckets]
theorem b012_mem : b012∈buckets := by simp [buckets]
theorem b013_mem : b013∈buckets := by simp [buckets]
theorem b014_mem : b014∈buckets := by simp [buckets]
theorem b015_mem : b015∈buckets := by simp [buckets]
theorem b016_mem : b016∈buckets := by simp [buckets]
theorem b017_mem : b017∈buckets := by simp [buckets]
theorem b018_mem : b018∈buckets := by simp [buckets]
theorem b019_mem : b019∈buckets := by simp [buckets]
theorem b020_mem : b020∈buckets := by simp [buckets]
theorem b021_mem : b021∈buckets := by simp [buckets]
theorem b022_mem : b022∈buckets := by simp [buckets]
theorem b023_mem : b023∈buckets := by simp [buckets]
theorem b024_mem : b024∈buckets := by simp [buckets]
theorem b025_mem : b025∈buckets := by simp [buckets]
theorem b026_mem : b026∈buckets := by simp [buckets]
theorem b027_mem : b027∈buckets := by simp [buckets]
theorem b028_mem : b028∈buckets := by simp [buckets]
theorem b029_mem : b029∈buckets := by simp [buckets]
theorem b030_mem : b030∈buckets := by simp [buckets]
theorem b031_mem : b031∈buckets := by simp [buckets]
theorem b032_mem : b032∈buckets := by simp [buckets]
theorem b033_mem : b033∈buckets := by simp [buckets]
theorem b034_mem : b034∈buckets := by simp [buckets]
theorem b035_mem : b035∈buckets := by simp [buckets]
theorem b036_mem : b036∈buckets := by simp [buckets]
theorem b037_mem : b037∈buckets := by simp [buckets]
theorem b038_mem : b038∈buckets := by simp [buckets]
theorem b039_mem : b039∈buckets := by simp [buckets]
theorem b040_mem : b040∈buckets := by simp [buckets]
theorem b041_mem : b041∈buckets := by simp [buckets]
theorem b042_mem : b042∈buckets := by simp [buckets]
theorem b043_mem : b043∈buckets := by simp [buckets]
theorem b044_mem : b044∈buckets := by simp [buckets]
theorem b045_mem : b045∈buckets := by simp [buckets]
theorem b046_mem : b046∈buckets := by simp [buckets]
theorem b047_mem : b047∈buckets := by simp [buckets]
theorem b048_mem : b048∈buckets := by simp [buckets]
theorem b049_mem : b049∈buckets := by simp [buckets]
theorem b050_mem : b050∈buckets := by simp [buckets]
theorem b051_mem : b051∈buckets := by simp [buckets]
theorem b052_mem : b052∈buckets := by simp [buckets]
theorem b053_mem : b053∈buckets := by simp [buckets]
theorem b054_mem : b054∈buckets := by simp [buckets]
theorem b055_mem : b055∈buckets := by simp [buckets]
theorem b056_mem : b056∈buckets := by simp [buckets]
theorem b057_mem : b057∈buckets := by simp [buckets]
theorem b058_mem : b058∈buckets := by simp [buckets]
theorem bucket_lookup_mem (b : Bucket) (hb:b∈buckets) (j:Nat) (hj:j<b.rs.length) : (b.rs[j]?).getD defaultInfo∈infos := by
  unfold infos allInfos
  apply List.mem_append.mpr;left
  apply List.mem_flatMap.mpr
  refine ⟨b,hb,?_⟩
  rw [List.getElem?_eq_getElem hj,Option.getD_some]
  exact List.getElem_mem hj
theorem frozen_lookup_mem (j:Nat) (hj:j<frozenInfos.length) : (frozenInfos[j]?).getD defaultInfo∈infos := by
  unfold infos allInfos
  apply List.mem_append.mpr;right
  rw [List.getElem?_eq_getElem hj,Option.getD_some]
  exact List.getElem_mem hj

end EP273.DeepInventoryData26
