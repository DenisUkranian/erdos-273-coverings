#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out"
lean --version
for mod in Basics Grid Prices Core Period Overlap Euler Table Tail Seven Necessary Integers Distortion Moment Projection Cylinder Pairs TwoLargest Budget Reserve DivisorAverage Example Potential Wheel Remainder Profiles Ordered Hall Assign Shift Incidence Reduction PrimePowers Support Conditional Fourteen SupportSize Ranks Alignment Fees Bands Nine PrivatePoints ProfilePrices FourSavings ProfileDensity ExtraSavings ProfileBudget SmoothBands Threshold Finite Terminal Charges Refund Cubic Compact OneIn24 Smooth24 Cover24 Disjoint Smooth22 Cover22 Ten Sift RankTree Twelve Pair107 RowSlack SideCosts SideValid Smooth20 Cover20 Fibre Packing Weighted Rotation Marginal OneWheel OneData OneExtra TwoPrimes Turn Singleton Lifting Forest Gap13 MaskCredit Split Bill Slices Rectangle BoxPrice PairPlan PairData Restricted PairBound ThirtyOne Thirteen Gap2268 Narrow Gap2016 Independent ProductGap AfterMarked Exclusive ParityCredit DenseBlock DensePotential DenseCylinders FiniteProducts; do
  lean -j1 -s 160000 -o "$out/$mod.olean" "$mod.lean"
done
lean Check.lean |tee "$out/axioms"
lean DenseCheck.lean |tee -a "$out/axioms"
if grep -Eq 'sorryAx|Lean.ofReduceBool|Lean.trustCompiler|Lean.ofReduceNat' "$out/axioms"; then exit 1;fi
