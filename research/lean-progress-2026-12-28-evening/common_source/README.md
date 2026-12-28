# Common source grouping and literal missing coefficient

This development formalizes exact arithmetic identities for the common-source coefficient at the 162 external-prime stages. The included dependency closure consists of 47 Lean source modules and previous available theorem-audit logs.

The central steps are:

- `CommonSourceRegroupCore273`: standalone coarse residue-column algebra.
- `CommonSourceGrouping273.stage_residue_sum`: specializes the regrouping identity to valid source rows, including routed large-key terms.
- `CommonCellGrouping273.cell_coarse_regroup` and `cell_source_regroup`: identify whole-cell evaluation with sums of stage-level mode terms.
- `CommonSourceStageInterface273.cell_source_stage_ledger` and `cell_source_upper`: attach the separate missing contributions without an extra aggregate ceiling and transport a common-denominator stage estimate to the source coefficient.
- `CommonSourceMissing273.source_missing_exact`: its 162 literal stage missing costs sum to **55,438,272,242**.
- `CommonSourceMissing273.oldZ_all`: checks the scalar Euler-prefix ledger for all stages.
- `CommonSourceMissing273.cell_source_literal_upper`: accepts semantic stage estimates at a common denominator and yields the corresponding upper bound using the checked literal coefficient.

The literal stage cost is
[
 operatorname{ceil}left(rac{(z-mathrm{known})c(q+1)}{16000q^2}
ight)
 +operatorname{ceil}left(rac{zc}{16000q^2(q-1)}
ight),
]
with natural-number subtraction in the implementation; the ceilings are computed separately. The remaining recurrence-dependent premise of `sourceMissing_actual` is the equality of represented occurrence mass with the recorded `D+E`. Actual source count functions and semantic stage upper bounds remain explicit inputs to the interface. The code does not silently assume these equalities, nor claim that the entire coefficient pipeline is verified end-to-end.

The archived logs for the new grouping/interface/missing modules are included, along with available logs for their dependencies. No compiled `.olean` files are distributed. To rerun with Lean 4.19.0, call `sh replay.sh`.
