import SourceMassRegistry273
import CompactFrameData887
namespace EP273.PackedFrameMass
open EP273.CachedFrame17 EP273.PackedFrameCertificate EP273.CommonSourceGrouping
open EP273.External42PackedBridge EP273.External42MassInvariant EP273.External42Steps
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000000
set_option Elab.async false

theorem compactMass887_checked : checkMass (frame clf887) 10542490091145362=true := by decide +kernel

theorem compactMass887_sound (h : PackedRep (frame clf887) (lawRun frozen31 (EP273.External42Budget.allRows.take 144))) :
    actualKnown 144=10542490091145362 := check_mass_sound 144 (frame clf887) 10542490091145362 h compactMass887_checked

theorem compactMissing887_sound (h : PackedRep (frame clf887) (lawRun frozen31 (EP273.External42Budget.allRows.take 144))) :
    sourceMissing 144=missingAt (actualEulerPrefix 144) (actualKnown 144) 907 1350 := by
  apply sourceMissing_actual 144 EP273.External42Budget.allRows[144] (by decide) (by decide)
  rw [compactMass887_sound h]
  decide

#print axioms compactMass887_checked
#print axioms compactMass887_sound
#print axioms compactMissing887_sound
end EP273.PackedFrameMass
