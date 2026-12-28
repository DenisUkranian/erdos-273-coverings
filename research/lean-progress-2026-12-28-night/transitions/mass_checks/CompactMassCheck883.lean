import SourceMassRegistry273
import CompactFrameData883
namespace EP273.PackedFrameMass
open EP273.CachedFrame17 EP273.PackedFrameCertificate EP273.CommonSourceGrouping
open EP273.External42PackedBridge EP273.External42MassInvariant EP273.External42Steps
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000000
set_option Elab.async false

theorem compactMass883_checked : checkMass (frame clf883) 10526450970620977=true := by decide +kernel

theorem compactMass883_sound (h : PackedRep (frame clf883) (lawRun frozen31 (EP273.External42Budget.allRows.take 143))) :
    actualKnown 143=10526450970620977 := check_mass_sound 143 (frame clf883) 10526450970620977 h compactMass883_checked

theorem compactMissing883_sound (h : PackedRep (frame clf883) (lawRun frozen31 (EP273.External42Budget.allRows.take 143))) :
    sourceMissing 143=missingAt (actualEulerPrefix 143) (actualKnown 143) 887 1350 := by
  apply sourceMissing_actual 143 EP273.External42Budget.allRows[143] (by decide) (by decide)
  rw [compactMass883_sound h]
  decide

#print axioms compactMass883_checked
#print axioms compactMass883_sound
#print axioms compactMissing883_sound
end EP273.PackedFrameMass
