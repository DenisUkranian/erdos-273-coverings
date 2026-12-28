import CompactMassActualFirst136
import CompactMassCheck853
import CompactActual853
import CompactMassCheck857
import CompactActual857
import CompactMassCheck859
import CompactActual859
import CompactMassCheck863
import CompactActual863
import CompactMassCheck877
import CompactActual877
import CompactMassCheck881
import CompactActual881
import CompactMassCheck883
import CompactActual883
import CompactMassCheck887
import CompactActual887
namespace EP273.PackedFrameMass
open EP273.CachedFrame17 EP273.CommonSourceGrouping EP273.External42CommonAssembly
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

 theorem actualKnown_k137 : actualKnown 137=10428850389370653 := compactMass853_sound compactActual853
 theorem actualMissing_k137 : sourceMissing 137=missingAt (actualEulerPrefix 137) (actualKnown 137) 857 1350 :=
   compactMissing853_sound compactActual853

 theorem actualKnown_k138 : actualKnown 138=10445297708317025 := compactMass857_sound compactActual857
 theorem actualMissing_k138 : sourceMissing 138=missingAt (actualEulerPrefix 138) (actualKnown 138) 859 1350 :=
   compactMissing857_sound compactActual857

 theorem actualKnown_k139 : actualKnown 139=10461732566226241 := compactMass859_sound compactActual859
 theorem actualMissing_k139 : sourceMissing 139=missingAt (actualEulerPrefix 139) (actualKnown 139) 863 1350 :=
   compactMissing859_sound compactActual859

 theorem actualKnown_k140 : actualKnown 140=10478116898382258 := compactMass863_sound compactActual863
 theorem actualMissing_k140 : sourceMissing 140=missingAt (actualEulerPrefix 140) (actualKnown 140) 877 1350 :=
   compactMissing863_sound compactActual863

 theorem actualKnown_k141 : actualKnown 141=10494264629347113 := compactMass877_sound compactActual877
 theorem actualMissing_k141 : sourceMissing 141=missingAt (actualEulerPrefix 141) (actualKnown 141) 881 1350 :=
   compactMissing877_sound compactActual877

 theorem actualKnown_k142 : actualKnown 142=10510363732671909 := compactMass881_sound compactActual881
 theorem actualMissing_k142 : sourceMissing 142=missingAt (actualEulerPrefix 142) (actualKnown 142) 883 1350 :=
   compactMissing881_sound compactActual881

 theorem actualKnown_k143 : actualKnown 143=10526450970620977 := compactMass883_sound compactActual883
 theorem actualMissing_k143 : sourceMissing 143=missingAt (actualEulerPrefix 143) (actualKnown 143) 887 1350 :=
   compactMissing883_sound compactActual883

 theorem actualKnown_k144 : actualKnown 144=10542490091145362 := compactMass887_sound compactActual887
 theorem actualMissing_k144 : sourceMissing 144=missingAt (actualEulerPrefix 144) (actualKnown 144) 907 1350 :=
   compactMissing887_sound compactActual887

/-- All source-prefix indices 0 through 144 have exact represented occurrence mass. -/
theorem first145_known (k : Nat) (hk : k<145) : actualKnown k=recordedKnown k := by
  by_cases hsmall:k<137
  · exact first137_known k hsmall
  have hh : k=137∨k=138∨k=139∨k=140∨k=141∨k=142∨k=143∨k=144 := by omega
  rcases hh with h|h|h|h|h|h|h|h
  · subst k; exact actualKnown_k137
  · subst k; exact actualKnown_k138
  · subst k; exact actualKnown_k139
  · subst k; exact actualKnown_k140
  · subst k; exact actualKnown_k141
  · subst k; exact actualKnown_k142
  · subst k; exact actualKnown_k143
  · subst k; exact actualKnown_k144

/-- Actual missing first/higher-power ledger entries for the first
145 source stages; no PackedRep premise remains. -/
theorem first145_missing (k : Nat) (hk : k<145) (r : EP273.External42Budget.Row)
    (hr : EP273.External42Budget.allRows[k]?=some r) :
    sourceMissing k=missingAt (actualEulerPrefix k) (actualKnown k) r.q r.c := by
  apply sourceMissing_actual k r
  · exact List.mem_range.mpr (Nat.lt_of_lt_of_le hk (by decide))
  · exact hr
  · have h:=first145_known k hk
    unfold recordedKnown at h
    rwa [hr] at h

#print axioms first145_known
#print axioms first145_missing
end EP273.PackedFrameMass
