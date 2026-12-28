#!/bin/sh
set -eu
export LEAN_PATH=.
LEAN=${LEAN:-lean}
for f in OuterCliqueLLL OuterSaturatedLLL OuterAdaptiveNormalization OuterFiniteProduct OuterLiteralEvents OuterLiteralSatModel OuterRectangleProduct OuterAdaptiveLiteral OuterIterativeCaps OuterWeightedSat OuterWeightedLiteral OuterWeightedAdaptive OuterWeightedRectangleCaps OuterIterativeLiteralMono; do
 "$LEAN" -o "${f}273.olean" "${f}273.lean"
done
