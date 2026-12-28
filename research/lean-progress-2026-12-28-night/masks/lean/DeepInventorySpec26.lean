import DeepInventory
namespace EP273.DeepInventoryData26
open EP273.DeepInventory EP273.RootPureInventory EP273.RootPureInventoryData
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def spec : Spec := ⟨907200, [28, 42, 70, 72, 96, 100, 108, 112, 126, 150, 162, 180, 192, 210, 240, 270, 280, 336, 378, 400, 420, 432, 540, 576, 600, 630], [720, 5040, 5040, 5040, 5040, 10080, 50400, 151200, 151200, 151200, 151200, 453600, 453600, 907200, 907200, 907200, 907200, 907200, 907200, 907200, 907200, 907200, 907200, 907200, 907200, 907200, 907200]⟩
theorem spec_checked : specOK spec=true := by decide

end EP273.DeepInventoryData26
