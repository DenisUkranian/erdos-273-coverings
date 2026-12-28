import CommonSourceStageInterface273
namespace EP273.CommonSourceGrouping
open EP273.ConditionalHinge EP273.PrefixCore EP273.PrefixRecurrence
open EP273.PrefixStepReplay EP273.External42Steps EP273.PrefixAssembly
open EP273.CRTWheelPacked EP273.External42Buckets EP273.External42CommonAssembly
open EP273.External42BucketReindex EP273.External42PackedBridge
open EP273.External42BucketSource EP273.PackedStageSound EP273.External42MassInvariant
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

/-- Literal common.cpp first omitted-moment coefficient and higher
q-power geometric coefficient. The two ceilings are separate. -/
def missingAt (z known q c : Nat) : Nat :=
  ceilDiv ((z-known)*c*(q+1)) (16000*q*q)+
  ceilDiv (z*c) (16000*q*q*(q-1))

def rowMissing (r : EP273.External42Budget.Row) : Nat := missingAt r.oldZ (r.D+r.E) r.q r.c

def sourceMissing (k : Nat) : Nat :=
  match EP273.External42Budget.allRows[k]? with
  | none=>0
  | some r=>rowMissing r

def actualKnown (k : Nat) : Nat := wt (lawRun frozen31 (EP273.External42Budget.allRows.take k)) Prod.snd

def actualEulerPrefix (k : Nat) : Nat := eulerRun (2^52) (EP273.External42Budget.allRows.take k)

/-- The independently rounded row missing costs add to the exact
literal coefficient from common.cpp, not a separately rounded proxy. -/
theorem source_missing_exact : wt stageList sourceMissing=55438272242 := by decide

/-- Check all prefix Euler upper values against the scalar row ledger.
This is only 162 scalar values, not the huge occurrence arrays. -/
def oldZCheck (k : Nat) : Bool :=
  match EP273.External42Budget.allRows[k]? with
  | none=>false
  | some r=>decide (r.oldZ=actualEulerPrefix k)

theorem oldZ_all : stageList.all oldZCheck=true := by decide

theorem oldZ_at (k : Nat) (r : EP273.External42Budget.Row) (hk : k∈stageList)
    (he : EP273.External42Budget.allRows[k]?=some r) : r.oldZ=actualEulerPrefix k := by
  have h:=List.all_eq_true.mp oldZ_all k hk
  unfold oldZCheck at h
  rw [he] at h
  exact of_decide_eq_true h

/-- The sole remaining massive recurrence-dependent premise here is
exact equality of represented occurrence mass with the recorded D+E.
The Euler prefix value and missing scalar arithmetic are fully checked. -/
theorem sourceMissing_actual (k : Nat) (r : EP273.External42Budget.Row) (hk : k∈stageList)
    (he : EP273.External42Budget.allRows[k]?=some r) (hknown : actualKnown k=r.D+r.E) :
    sourceMissing k=missingAt (actualEulerPrefix k) (actualKnown k) r.q r.c := by
  unfold sourceMissing rowMissing
  rw [he]
  dsimp only
  rw [oldZ_at k r hk he,hknown]

/-- Exact whole coefficient with the source's literal missing scalar. -/
theorem cell_source_literal_missing (cell : Nat) (H : Nat→Nat) (E : Nat→Nat→Nat) (hmax : Nat) :
    cellSource (decide (85000<cell)) (fun i=>H (unitAt i)) E 55438272242 hmax=
      wt stageList (fun k=>stageMode cell H E k+hmax*sourceMissing k) := by
  rw [←source_missing_exact]
  exact cell_source_stage_ledger cell H E sourceMissing hmax

/-- The common-denominator upper-bound bridge at the literal 55,438,272,242
missing coefficient, ready to accept actual stage semantic bounds. -/
theorem cell_source_literal_upper (cell : Nat) (H : Nat→Nat) (E : Nat→Nat→Nat)
    (charge : Nat→Nat) (hmax Q D : Nat)
    (hstage : ∀ k∈stageList,Q*charge k≤D*(stageMode cell H E k+hmax*sourceMissing k)) :
    Q*wt stageList charge≤D*cellSource (decide (85000<cell)) (fun i=>H (unitAt i)) E 55438272242 hmax := by
  rw [←source_missing_exact]
  exact cell_source_upper cell H E sourceMissing charge hmax Q D hstage

#print axioms source_missing_exact
#print axioms oldZ_all
#print axioms sourceMissing_actual
#print axioms cell_source_literal_upper
end EP273.CommonSourceGrouping
