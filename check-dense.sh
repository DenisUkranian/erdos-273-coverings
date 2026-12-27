#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out"
lean --version
for mod in DenseBlock DensePotential DenseCylinders FiniteProducts; do
  lean -o "$out/$mod.olean" "$mod.lean"
done
lean DenseCheck.lean | tee "$out/axioms"
if grep -Eq 'sorryAx|Lean.ofReduceBool|Lean.trustCompiler|Lean.ofReduceNat' "$out/axioms"; then exit 1; fi
echo DENSE_LEAN_PASS
