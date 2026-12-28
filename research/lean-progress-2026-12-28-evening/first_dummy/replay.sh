#!/bin/sh
set -eu
cd "$(dirname "$0")"
export LEAN_PATH=.
LEAN=${LEAN:-lean}
for f in OuterCliqueLLL OuterSaturatedLLL OuterAdaptiveNormalization OuterFiniteProduct OuterLiteralEvents OuterLiteralSatModel OuterRectangleProduct OuterAdaptiveLiteral OuterWeightedSat OuterWeightedLiteral OuterWeightedAdaptive OuterDummyInflation OuterFirstDummy OuterFirstDummyPartition OuterAdaptiveFirstDummy; do
 "$LEAN" -o "${f}273.olean" "${f}273.lean"
done
