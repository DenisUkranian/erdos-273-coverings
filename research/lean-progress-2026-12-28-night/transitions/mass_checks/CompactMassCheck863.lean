import SourceMassRegistry273
import CompactFrameData863
namespace EP273.PackedFrameMass
open EP273.CachedFrame17 EP273.PackedFrameCertificate EP273.CommonSourceGrouping
open EP273.External42PackedBridge EP273.External42MassInvariant EP273.External42Steps
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000000
set_option Elab.async false

theorem compactMass863_checked : checkMass (frame clf863) 10478116898382258=true := by decide +kernel

theorem compactMass863_sound (h : PackedRep (frame clf863) (lawRun frozen31 (EP273.External42Budget.allRows.take 140))) :
    actualKnown 140=10478116898382258 := check_mass_sound 140 (frame clf863) 10478116898382258 h compactMass863_checked

theorem compactMissing863_sound (h : PackedRep (frame clf863) (lawRun frozen31 (EP273.External42Budget.allRows.take 140))) :
    sourceMissing 140=missingAt (actualEulerPrefix 140) (actualKnown 140) 877 1350 := by
  apply sourceMissing_actual 140 EP273.External42Budget.allRows[140] (by decide) (by decide)
  rw [compactMass863_sound h]
  decide

#print axioms compactMass863_checked
#print axioms compactMass863_sound
#print axioms compactMissing863_sound
end EP273.PackedFrameMass
