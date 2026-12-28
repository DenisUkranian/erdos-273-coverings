import SourceMassRegistry273
import CompactFrameData853
namespace EP273.PackedFrameMass
open EP273.CachedFrame17 EP273.PackedFrameCertificate EP273.CommonSourceGrouping
open EP273.External42PackedBridge EP273.External42MassInvariant EP273.External42Steps
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000000
set_option Elab.async false

theorem compactMass853_checked : checkMass (frame clf853) 10428850389370653=true := by decide +kernel

theorem compactMass853_sound (h : PackedRep (frame clf853) (lawRun frozen31 (EP273.External42Budget.allRows.take 137))) :
    actualKnown 137=10428850389370653 := check_mass_sound 137 (frame clf853) 10428850389370653 h compactMass853_checked

theorem compactMissing853_sound (h : PackedRep (frame clf853) (lawRun frozen31 (EP273.External42Budget.allRows.take 137))) :
    sourceMissing 137=missingAt (actualEulerPrefix 137) (actualKnown 137) 857 1350 := by
  apply sourceMissing_actual 137 EP273.External42Budget.allRows[137] (by decide) (by decide)
  rw [compactMass853_sound h]
  decide

#print axioms compactMass853_checked
#print axioms compactMass853_sound
#print axioms compactMissing853_sound
end EP273.PackedFrameMass
