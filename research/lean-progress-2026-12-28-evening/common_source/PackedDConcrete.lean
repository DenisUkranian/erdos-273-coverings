import CRTWheelPacked
import External42Steps
namespace EP273.PackedDConcrete
open EP273.PackedLanes
open EP273.CRTWheelPacked
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 2000000
def actualN8 : Nat := 5963002682*2^(128*4842)+4163357728*2^(128*2990)
def expectedFloor : Nat := 177364743*2^(128*4842)+123835744*2^(128*2990)
def expectedShift : Nat := 177364743*2^(128*5443)+123835744*2^(128*3639)
def ann : Nat := 133955967500609
def fastFloor (P a : Nat) : Nat := ((P*a) >>> 52) &&& fastFloorMask 128 52 5760
theorem actualFloor : fastFloor actualN8 ann=expectedFloor := by decide
theorem actualShift : wheelMultiply expectedFloor 128 41=expectedShift := by decide
theorem combined : wheelMultiply (fastFloor actualN8 ann) 128 41=expectedShift := by rw [actualFloor,actualShift]
#print axioms actualFloor
#print axioms actualShift
#print axioms combined
end EP273.PackedDConcrete
