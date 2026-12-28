#!/bin/sh
set -eu
LEAN=${LEAN:-lean}
export LEAN_PATH=.
for f in Reduction273 CRT273 OuterCliqueLLL273 OuterSaturatedLLL273 OuterAdaptiveNormalization273 OuterFiniteProduct273 OuterLiteralEvents273 OuterLiteralSatModel273 OuterRectangleProduct273 OuterAdaptiveLiteral273 OuterLopsidedLLL273 OuterLopProduct273 OuterLaminarLop273 OuterConflictFactors273 OuterConflictQueryCaps273 OuterConflictLiteralModel273 OuterConflictArbitraryRect273 OuterConflictNormalization273 OuterSelfConflict273 OuterSelfConflictArbitrary273 OuterDummyInflation273 OuterFirstDummy273 OuterFirstDummyPartition273 OuterConflictDummy273 OuterConflictSurvival273 OuterConflictCRT273; do
 "$LEAN" -o "$f.olean" "$f.lean"
done
for f in OuterCanonicalProjection273 OuterCanonicalLaminar273 OuterCanonicalAssembly273; do
 "$LEAN" -o "$f.olean" "$f.lean"
done
for f in OuterCanonicalInventory273 ProjectionCRT273 OuterInnerSurvivorBridge273; do
 "$LEAN" -o "$f.olean" "$f.lean"
done
"$LEAN" -o OuterCRTPeriod273.olean OuterCRTPeriod273.lean
"$LEAN" -o OuterActualNormalization273.olean OuterActualNormalization273.lean
"$LEAN" -o OuterInnerWeightedSelection273.olean OuterInnerWeightedSelection273.lean
"$LEAN" -o OuterActualExactCharge273.olean OuterActualExactCharge273.lean
"$LEAN" -o OuterExactInnerBudget273.olean OuterExactInnerBudget273.lean
"$LEAN" -o OuterActualOptimalOrder273.olean OuterActualOptimalOrder273.lean
"$LEAN" -o OuterOptimalInnerBudget273.olean OuterOptimalInnerBudget273.lean
"$LEAN" -o OuterCriticalAxis273.olean OuterCriticalAxis273.lean
"$LEAN" -o OuterPivotCritical273.olean OuterPivotCritical273.lean
"$LEAN" -o OuterResidualIncidence273.olean OuterResidualIncidence273.lean
"$LEAN" -o OuterVertexCoverFiber273.olean OuterVertexCoverFiber273.lean
"$LEAN" -o OuterFiberCounting273.olean OuterFiberCounting273.lean
"$LEAN" -o OuterInternalPivotDebit273.olean OuterInternalPivotDebit273.lean
"$LEAN" -o OuterComponentRouting273.olean OuterComponentRouting273.lean
