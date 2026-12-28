import SourceMassRegistry273
import CompactFrameData881
namespace EP273.PackedFrameMass
open EP273.CachedFrame17 EP273.PackedFrameCertificate EP273.CommonSourceGrouping
open EP273.External42PackedBridge EP273.External42MassInvariant EP273.External42Steps
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000000
set_option Elab.async false

theorem compactMass881_checked : checkMass (frame clf881) 10510363732671909=true := by decide +kernel

theorem compactMass881_sound (h : PackedRep (frame clf881) (lawRun frozen31 (EP273.External42Budget.allRows.take 142))) :
    actualKnown 142=10510363732671909 := check_mass_sound 142 (frame clf881) 10510363732671909 h compactMass881_checked

theorem compactMissing881_sound (h : PackedRep (frame clf881) (lawRun frozen31 (EP273.External42Budget.allRows.take 142))) :
    sourceMissing 142=missingAt (actualEulerPrefix 142) (actualKnown 142) 883 1350 := by
  apply sourceMissing_actual 142 EP273.External42Budget.allRows[142] (by decide) (by decide)
  rw [compactMass881_sound h]
  decide

#print axioms compactMass881_checked
#print axioms compactMass881_sound
#print axioms compactMissing881_sound
end EP273.PackedFrameMass
