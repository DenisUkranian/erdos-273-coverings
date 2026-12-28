import CommonCellGrouping273
namespace EP273.CommonSourceGrouping
open EP273.ConditionalHinge EP273.PrefixCore EP273.PrefixRecurrence
open EP273.PrefixStepReplay EP273.External42Steps EP273.PrefixAssembly
open EP273.CRTWheelPacked EP273.External42Buckets EP273.External42CommonAssembly
open EP273.External42BucketReindex EP273.External42PackedBridge
open EP273.External42BucketSource EP273.PackedStageSound EP273.External42MassInvariant
set_option autoImplicit false
set_option maxHeartbeats 100000

/-- The mathematical per-stage coefficient before the separate
first/third-power missing ledgers. H and E are source count functions. -/
def stageMode (cell : Nat) (H : Nat→Nat) (E : Nat→Nat→Nat) (k : Nat) : Nat :=
  match EP273.External42Budget.allRows[k]? with
  | none=>0
  | some r=>
    let xs:=lawRun frozen31 (EP273.External42Budget.allRows.take k)
    wt xs (coarseMode r.q cell r.c H)+wt xs (exactMode r.q cell r.c (E k))

/-- Source cell identity with the two mathematical mode charges.
Combined with `modeSourceC_split`, the only remaining data interface
is the actual exact/coarse count functions and missing ledger. -/
theorem cell_source_stage_modes (cell : Nat) (H : Nat→Nat) (E : Nat→Nat→Nat)
    (missing hmax : Nat) :
    cellSource (decide (85000<cell)) (fun i=>H (unitAt i)) E missing hmax=
      wt stageList (stageMode cell H E)+hmax*missing := by
  rw [cell_source_regroup]
  apply congrArg (fun z=>z+hmax*missing)
  apply wt_congr
  intro k _
  unfold stageMode
  cases hy:EP273.External42Budget.allRows[k]? with
  | none=>rfl
  | some r=>
    dsimp only
    rw [←wt_add]
    apply wt_congr
    intro x _
    exact sourceAtom_mode_split r.q cell r.c H (E k) x

/-- Add the non-overlapping missing contributions stage-wise, with
no additional ceiling at the total. -/
theorem cell_source_stage_ledger (cell : Nat) (H : Nat→Nat) (E : Nat→Nat→Nat)
    (miss : Nat→Nat) (hmax : Nat) :
    cellSource (decide (85000<cell)) (fun i=>H (unitAt i)) E (wt stageList miss) hmax=
      wt stageList (fun k=>stageMode cell H E k+hmax*miss k) := by
  rw [cell_source_stage_modes,wt_add,←wt_mul_left]

/-- Semantic stage upper bounds at one common denominator can be
transported directly to the exact source cell coefficient. All source
count, stage, and denominator conditions remain explicit premises. -/
theorem cell_source_upper (cell : Nat) (H : Nat→Nat) (E : Nat→Nat→Nat)
    (miss charge : Nat→Nat) (hmax Q D : Nat)
    (hstage : ∀ k∈stageList,Q*charge k≤D*(stageMode cell H E k+hmax*miss k)) :
    Q*wt stageList charge≤D*cellSource (decide (85000<cell)) (fun i=>H (unitAt i)) E (wt stageList miss) hmax := by
  rw [cell_source_stage_ledger,←wt_mul_left,←wt_mul_left]
  exact wt_mono _ _ _ hstage

#print axioms cell_source_stage_modes
#print axioms cell_source_stage_ledger
#print axioms cell_source_upper
end EP273.CommonSourceGrouping
