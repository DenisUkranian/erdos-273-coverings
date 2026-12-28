import SourceMassRegistry273
import CompactFrameData859
namespace EP273.PackedFrameMass
open EP273.CachedFrame17 EP273.PackedFrameCertificate EP273.CommonSourceGrouping
open EP273.External42PackedBridge EP273.External42MassInvariant EP273.External42Steps
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000000
set_option Elab.async false

theorem compactMass859_checked : checkMass (frame clf859) 10461732566226241=true := by decide +kernel

theorem compactMass859_sound (h : PackedRep (frame clf859) (lawRun frozen31 (EP273.External42Budget.allRows.take 139))) :
    actualKnown 139=10461732566226241 := check_mass_sound 139 (frame clf859) 10461732566226241 h compactMass859_checked

theorem compactMissing859_sound (h : PackedRep (frame clf859) (lawRun frozen31 (EP273.External42Budget.allRows.take 139))) :
    sourceMissing 139=missingAt (actualEulerPrefix 139) (actualKnown 139) 863 1350 := by
  apply sourceMissing_actual 139 EP273.External42Budget.allRows[139] (by decide) (by decide)
  rw [compactMass859_sound h]
  decide

#print axioms compactMass859_checked
#print axioms compactMass859_sound
#print axioms compactMissing859_sound
end EP273.PackedFrameMass
