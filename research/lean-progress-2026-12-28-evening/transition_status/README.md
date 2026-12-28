# Compact transition certificates: status

These status records summarize two previously kernel-checked compact packed transitions in the 48 x 17 CRT representation.

- At prime 31, theorem `EP273.CachedFrame17.compactActual31` proves unconditionally the represented packed recurrence state for the first external-prime stage.
- At prime 1021, theorem `EP273.CachedFrame17.compactActualBlock1021` proves the local packed transition under the explicit predecessor-representation hypothesis `PackedRep (frame clf1019) (sourceState 161)`.

Both theorem audits list only `propext`, `Classical.choice`, and `Quot.sound`. The compact transition source/data archives are not reproduced in this small release; only the status and audit excerpts are included. The two endpoints do not establish the entire intervening packed recurrence. They must not be represented as an unconditional 162-stage chain.
