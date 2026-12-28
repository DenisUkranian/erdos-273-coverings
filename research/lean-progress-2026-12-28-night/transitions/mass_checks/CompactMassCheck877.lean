import SourceMassRegistry273
import CompactFrameData877
namespace EP273.PackedFrameMass
open EP273.CachedFrame17 EP273.PackedFrameCertificate EP273.CommonSourceGrouping
open EP273.External42PackedBridge EP273.External42MassInvariant EP273.External42Steps
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000000
set_option Elab.async false

theorem compactMass877_checked : checkMass (frame clf877) 10494264629347113=true := by decide +kernel

theorem compactMass877_sound (h : PackedRep (frame clf877) (lawRun frozen31 (EP273.External42Budget.allRows.take 141))) :
    actualKnown 141=10494264629347113 := check_mass_sound 141 (frame clf877) 10494264629347113 h compactMass877_checked

theorem compactMissing877_sound (h : PackedRep (frame clf877) (lawRun frozen31 (EP273.External42Budget.allRows.take 141))) :
    sourceMissing 141=missingAt (actualEulerPrefix 141) (actualKnown 141) 881 1350 := by
  apply sourceMissing_actual 141 EP273.External42Budget.allRows[141] (by decide) (by decide)
  rw [compactMass877_sound h]
  decide

#print axioms compactMass877_checked
#print axioms compactMass877_sound
#print axioms compactMissing877_sound
end EP273.PackedFrameMass
