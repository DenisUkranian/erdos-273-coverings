import CommonSourceGrouping273
namespace EP273.CommonSourceGrouping
open EP273.ConditionalHinge EP273.PrefixCore EP273.PrefixRecurrence
open EP273.PrefixStepReplay EP273.External42Steps EP273.PrefixAssembly
open EP273.CRTWheelPacked EP273.External42Buckets EP273.External42CommonAssembly
open EP273.External42BucketReindex EP273.External42PackedBridge
open EP273.External42BucketSource EP273.PackedStageSound EP273.External42MassInvariant
set_option autoImplicit false
set_option maxHeartbeats 200000

/-- Combining all coarse stage columns before subtraction is exactly
 the same as summing individual stage-wise mode charges. -/
theorem cell_coarse_regroup (large : Bool) (H : Nat→Nat) :
    cellCoarse large (fun i=>H (unitAt i))=
      wt stageList (fun k=>match EP273.External42Budget.allRows[k]? with
        | none=>0
        | some r=>
          let xs:=lawRun frozen31 (EP273.External42Budget.allRows.take k)
          wt xs (coarseTerm r.q r.c false H)+
            if large then wt xs (coarseTerm r.q r.c true H) else 0) := by
  unfold cellCoarse
  have he : wt (List.range lanes) (fun i=>
      H (unitAt i)*fullA large (H (unitAt i)) (unitAt i)-fullB large (H (unitAt i)) (unitAt i))=
      wt (List.range lanes) (fun i=>wt stageList (fun k=>
        (H (unitAt i)*stageA false (H (unitAt i)) (unitAt i) k-
          stageB false (H (unitAt i)) (unitAt i) k)+
        if large then H (unitAt i)*stageA true (H (unitAt i)) (unitAt i) k-
          stageB true (H (unitAt i)) (unitAt i) k else 0)) := by
    apply wt_congr
    intro i _
    exact full_value _ _ _
  rw [he,EP273.External42SourceMap.wt_swap]
  apply wt_congr
  intro k hk
  have hK:=List.mem_range.mp hk
  let r:=EP273.External42Budget.allRows[k]
  let xs:=lawRun frozen31 (EP273.External42Budget.allRows.take k)
  have hr:r∈EP273.External42Budget.allRows:=List.getElem_mem _
  have hb:=actual_bucket_bounds r hr
  have hu:Nat.gcd r.q W=1:=hb.2.2.2.2
  have hq:0<r.q:=Nat.lt_of_lt_of_le (by decide:0<31) hb.1
  have hc:0<r.c:=hb.2.2.1
  have hv:∀ x∈xs,KeyValid x.1:=(actual_law_invariants k).2.1
  unfold stageA stageB
  rw [List.getElem?_eq_getElem hK]
  dsimp only
  cases large
  · simp only [Bool.false_eq_true,if_false,Nat.add_zero]
    exact stage_residue_sum _ _ _ _ _ hq hc hu hv
  · simp only [if_true]
    rw [wt_add]
    rw [stage_residue_sum _ _ _ _ _ hq hc hu hv,
      stage_residue_sum _ _ _ _ _ hq hc hu hv]

def exactAtom (q c : Nat) (large : Bool) (H : Nat→Nat) (x : PriorKey×Nat) : Nat :=
  match x.1.v with
  | .residue _=>0
  | .exact v=>if allowedTask q v large then lineValue (exactLine q c x.1.N x.2) (H v) else 0

def sourceAtom (q c : Nat) (large : Bool) (H E : Nat→Nat) (x : PriorKey×Nat) : Nat :=
  coarseTerm q c false H x+(if large then coarseTerm q c true H x else 0)+exactAtom q c large E x

/-- Exact regrouping including D and E lines, exact task selection,
large-cell fallback and one shared missing charge. -/
theorem cell_source_regroup (large : Bool) (H : Nat→Nat) (E : Nat→Nat→Nat)
    (missing hmax : Nat) :
    cellSource large (fun i=>H (unitAt i)) E missing hmax=
      wt stageList (fun k=>match EP273.External42Budget.allRows[k]? with
        | none=>0
        | some r=>wt (lawRun frozen31 (EP273.External42Budget.allRows.take k))
          (sourceAtom r.q r.c large H (E k)))+hmax*missing := by
  unfold cellSource cellExact
  rw [cell_coarse_regroup,←wt_add]
  apply congrArg (fun z=>z+hmax*missing)
  apply wt_congr
  intro k hk
  cases hy:EP273.External42Budget.allRows[k]? with
  | none=>rfl
  | some r=>
    dsimp only
    unfold rawExactStage sourceAtom exactAtom
    cases large
    · simp only [Bool.false_eq_true,if_false,Nat.add_zero]
      rw [wt_add]; rfl
    · simp only [if_true]
      rw [wt_add,wt_add]; rfl

/-- Convert separate D/big-E columns into the mathematical mode
split used by the actual stage theorem. -/
def coarseMode (q cell c : Nat) (H : Nat→Nat) (x : PriorKey×Nat) : Nat :=
  if coarseKey q cell x.1 then lineValue (firstLine q c x.1.N x.2) (H (keyValue x.1*q%W))+
    lineValue (secondLine q c x.2) (H (keyValue x.1*q*q%W)) else 0

def exactMode (q cell c : Nat) (H : Nat→Nat) (x : PriorKey×Nat) : Nat :=
  match x.1.v with
  | .exact v=>if cell≤85000∨v≤vcut q then lineValue (exactLine q c x.1.N x.2) (H v) else 0
  | .residue _=>0

theorem sourceAtom_mode_split (q cell c : Nat) (H E : Nat→Nat) (x : PriorKey×Nat) :
    sourceAtom q c (decide (85000<cell)) H E x=coarseMode q cell c H x+exactMode q cell c E x := by
  rcases x with ⟨⟨N,k⟩,w⟩
  cases k with
  | residue r=>
    by_cases ht : 85000<cell <;>
      simp [sourceAtom,coarseTerm,exactAtom,coarseMode,exactMode,coarseKey,isBigKey,ht]
  | exact v=>
    by_cases ht : 85000<cell
    · have hs : ¬cell≤85000:=by omega
      by_cases hb : vcut q<v
      · have hnot : ¬v≤vcut q:=by omega
        simp [sourceAtom,coarseTerm,exactAtom,coarseMode,exactMode,coarseKey,isBigKey,allowedTask,ht,hs,hb,hnot]
      · have hle:v≤vcut q:=by omega
        simp [sourceAtom,coarseTerm,exactAtom,coarseMode,exactMode,coarseKey,isBigKey,allowedTask,ht,hs,hb,hle]
    · have hs:cell≤85000:=by omega
      simp [sourceAtom,coarseTerm,exactAtom,coarseMode,exactMode,coarseKey,isBigKey,allowedTask,ht,hs]

#print axioms sourceAtom_mode_split
#print axioms cell_coarse_regroup
#print axioms cell_source_regroup
end EP273.CommonSourceGrouping
