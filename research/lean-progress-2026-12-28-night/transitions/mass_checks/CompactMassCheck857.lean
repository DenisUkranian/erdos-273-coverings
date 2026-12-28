import SourceMassRegistry273
import CompactFrameData857
namespace EP273.PackedFrameMass
open EP273.CachedFrame17 EP273.PackedFrameCertificate EP273.CommonSourceGrouping
open EP273.External42PackedBridge EP273.External42MassInvariant EP273.External42Steps
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000000
set_option Elab.async false

theorem compactMass857_checked : checkMass (frame clf857) 10445297708317025=true := by decide +kernel

theorem compactMass857_sound (h : PackedRep (frame clf857) (lawRun frozen31 (EP273.External42Budget.allRows.take 138))) :
    actualKnown 138=10445297708317025 := check_mass_sound 138 (frame clf857) 10445297708317025 h compactMass857_checked

theorem compactMissing857_sound (h : PackedRep (frame clf857) (lawRun frozen31 (EP273.External42Budget.allRows.take 138))) :
    sourceMissing 138=missingAt (actualEulerPrefix 138) (actualKnown 138) 859 1350 := by
  apply sourceMissing_actual 138 EP273.External42Budget.allRows[138] (by decide) (by decide)
  rw [compactMass857_sound h]
  decide

#print axioms compactMass857_checked
#print axioms compactMass857_sound
#print axioms compactMissing857_sound
end EP273.PackedFrameMass
