# Weighted first-dummy survival

This source set is from the previously kernel-checked Lean 4.19.0 archive. It includes all 15 source dependencies and an ordered replay script.

Let (Z) be the avoiding mass for a finite product and let (G) be the avoiding mass on the all-real assignments. Each coordinate has a distinguished dummy atom of base fraction (d_i=D_i/C_i). Replacing a coordinate by its dummy cannot falsify avoidance of any real-only rectangle. Assume the adaptive saturation certificate bounds the conditional dummy mass by (h_i).

The first-dummy events partition avoiding assignments that are not all-real. For any fixed coordinate order,
[
 G/Z ge 1-sum_i h_iprod_{j<i}(1-d_j).
]
The bound means an unnormalized inequality when denominators vanish and is used with explicit positive totals and rounded charge certificates. The same real submeasure retains its earlier product rectangle upper caps.

Relevant checked theorems:
- `OuterDummyInflation273` establishes conditional dummy inflation/real deflation.
- `OuterFirstDummy273.real_prefix_deflation` gives the iterated prefix bound.
- `OuterFirstDummyPartition273` implements the ordered first-dummy decomposition.
- `OuterAdaptiveFirstDummy273.weighted_adaptive_firstDummy_mass` and `weighted_adaptive_firstDummy_survival` give the adaptive inequality and survival criterion.

The separate [mathematical sharpness proof](../sharpness/PROOF.md) is not claimed as a kernel-checked theorem. Explicit scalar bounds for an actual EP273 covering system still have to be discharged.
