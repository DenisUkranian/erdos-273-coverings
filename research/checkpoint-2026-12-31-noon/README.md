# Key 63 / fullcap research checkpoint — 31 December 2026, noon Kyiv

**Research status: OPEN.** This is a verified partial checkpoint, not a resolution of Erdős Problem 273 or the complete six-anchor key. All masks are indexed in the existing zero-based normalized order.

## Results and exact scope

| Result | Excluded / total | Remaining |
|---|---:|---:|
| Key 63, arbitrary exterior ranks, powers, residue assignments and prime factors, conditional on the inherited analytic source/distortion bridge | 3,727 / 13,700 | 9,973 |
| Greatest prime factor of every modulus at most 59, arbitrary ranks and powers, under the inherited mask/source reduction | 13,700 / 13,700 | 0 |
| Same restricted prime-factor cutoff, at most 61 | 13,695 / 13,700 | 5 |
| Restricted old-support model with mixed smooth parts dividing 302400 and arbitrary far tail, including verified transfers | 13,418 / 13,700 | 282 |
| Lean p31 fullcap numerator, actual source and numerical bins | 419 / 419 | 0 |

These rows are **different scopes**, not cumulative exclusions. The first row increased by 396 from the preceding 3,331-mask registry; it is a conditional computational classification, not an end-to-end Lean proof. The remaining five masks at prime-factor cutoff 61 are 4643, 4826, 4961, 5026 and 5032. The cutoff result does not remove the rest of the prime tail. The restricted-old-support far-tail row does not cover all mixed smooth factors or all old mixed configurations.

### Unbounded smooth/exterior exponent prefix

The fullwheel calculation uses an unbounded convex hinge, an actual-label omission correction and an exact wheel of modulus 15015. Conditional geometric residue tails account for arbitrarily high smooth and exterior powers. Rounding is directed; exact Grid26 / Grid44 raises close the three exceptional masks (4643, 4826, 5026) at cutoff 59. The recomputed integer minimum reserve is 155105 / 10^12. The higher cutoff 61 has five open cases after four additional exact Grid26 raises. This is a finite-prime-support result only, not an unrestricted-tail theorem.

### Fullcap Lean milestone

The theorem `EP273.NativeFullPackedAll.fullRawActual` in `fullcapraw10/PackedFullActualAll.lean` binds the fullcap numerator to the actual physical source, with 419 numerical and physical bins and all 37,730 rows kernel checked in Lean 4.19.0. The audited theorem uses only standard Lean axioms `propext`, `Classical.choice` and `Quot.sound`. Residual raw source aggregates and the complete Key 63 theorem remain unfinished. The source ZIP includes the new sources, replay instructions, logs and artifact hash inventory; it requires the existing recovery dependencies documented there and is not a standalone formalization of the problem.

### Individual proof trees

- 407: 426 strict leaves, 74 joins, one checked transfer; whole mask under inherited source assumptions.
- 13492: 27 strict leaves, six joins, no unresolved branches; same scope.
- 13089: 1,091 independently audited strict leaves, 11/12 positive second-level parents closed. Branch `r28=2, r42=0` remains open.
- 9464: a single fixed depth-three parent `r28=1, r42=0, r70=2` is fully audited (4,003 strict leaves); whole mask not closed.
No partial tree has been credited as an additional full mask.

## Downloads and reproduction

- [EP273_Key63_Final_Checkpoint_20261231.tar.gz](EP273_Key63_Final_Checkpoint_20261231.tar.gz) — Latest exact registries, q61 data, checks and scope notes.
- [EP273_Key63_AllRanks_Through59.tar.gz](EP273_Key63_AllRanks_Through59.tar.gz) — Full unrestricted-exponent/rank prefix through 59, exact sources and replay.
- [EP273_Key63_Mask407_Verified.tar.gz](EP273_Key63_Mask407_Verified.tar.gz) — Complete conditional arbitrary-exterior mask 407, audited.
- [EP273_Key63_Mask13492_Verified.tar.gz](EP273_Key63_Mask13492_Verified.tar.gz) — Complete conditional arbitrary-exterior mask 13492, audited.
- [EP273_Key63_Mask13089_Partial.tar.gz](EP273_Key63_Mask13089_Partial.tar.gz) — Partial mask 13089, 11 of 12 positive second-level parents audited.
- [EP273_Key63_Mask9464_D3_Audited.tar.gz](EP273_Key63_Mask9464_D3_Audited.tar.gz) — Fixed depth-3 parent of mask 9464, audited, not full mask.
- [EP273_Fullcap_419_Source_20261231.zip](EP273_Fullcap_419_Source_20261231.zip) — Lean p31 fullcap source and kernel-check records (existing dependencies required).

See [SHA256SUMS](SHA256SUMS). The archives are unchanged copies of the checked research snapshots. Each contains its own scope and replay notes. Historical private-checkpoint labels in the byte-identical archives refer to the pre-publication stage; they are now published with authorization. The original normalized mask and inherited analytic reduction remain the same as in the earlier repository checkpoints.

**Unrestricted EP273 remains open.**
