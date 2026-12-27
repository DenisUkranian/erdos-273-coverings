# Computational supplements · 27 December 2026

[Overview](../README.md) · [Analytical Lean work](../ANALYTIC.md)

These are separately checked integer/rational certificates. They
retain their original dependencies and are not asserted to be
end-to-end formal Lean proofs. They require Python 3 and a C++17
compiler (OpenMP for the single-axis certificate), and may take
substantial time. The Lean proof check does not run them.

| Supplement | Outcome | Verification |
|---|---|---|
| [Screened cubic tail](screened-cubic/README.md) | Improved finite cutoffs $2^{384}$ and $2^{29}$; missed-density threshold $1.88108\cdot10^{-10}$ | `bash screened-cubic/check.sh` |
| [Single-axis separation](single-axis/README.md) | Uniform density for one rough prime per modulus; necessary mixed price | `bash single-axis/check.sh` |
| [Mixed-prime graph](mixed-graph/README.md) | Forest and two-vertex-cover obstruction; localized dense interactions | `bash mixed-graph/check.sh` |

Each package preserves its mathematical assumptions and exact
reference outputs. Deterministic large tables are regenerated
and checked by SHA-256, avoiding large generated files in the
repository. The previous work on the larger cutoff and stronger
modulus-count estimate remains in [FINITE.md](../FINITE.md) and
[SPLIT.md](../SPLIT.md), respectively. The count 13,093 in the
screened-cubic supplement is a separate bound within its tighter
cutoff, not a replacement for the 18,219 bound at the earlier
larger cutoffs.

No package resolves the unrestricted existence question.
