# Batch 194 — conditional key/mask progress (31 December 2026)

This is an incremental research checkpoint, not a proof of EP273 or of any
additional complete key. Overlay the archive onto the extracted Batch 193
checkpoint (SHA-256 28085e50c4e0475f947507489f909812eea724598eff2a4030b5e0949abffac5).
The same historical analytic exterior tariffs and smooth-projection assumptions
remain in force. The claims below are conditional on those inputs.

- 21 new directly checked complete key/mask trees: 18 for key 23 and 3 for key 39.
  The verified fixed-point transfer increases the registry by 32 conditional
  pairs (29 for key 23, 3 for key 39). Run
  `python root/batch194/transfer194.py` from the merged directory. The final
  registry and exact accepted receipts are included. The 7,038 distinct
  direct mapping edges and 402 split targets (33,535 branch maps) are checked.
- The generic `root/batch194/FractionalForest.lean` file passes Lean 4.19.0.
  It formalizes local telescoping, credit and live-set containment lemmas,
  not the full analytic tariffs or all C++ output.
- For key 61, mask 4826: the joined audit proves 35/36 depth-two obligations,
  1094/1096 depth-four obligations, and 5230/5233 original depth-six
  obligations. The frozen frontier contains 702 exact unfinished prefixes.
  Run `python audit_all_20261231b.py` inside `batch61/frontier61`.
  The three unfinished depth-six roots are explicitly identified in the log.
  No unfinished or capped branch is counted as a proof.
- For key 27, mask 4643: two previous fixed-prefix obstacles are closed by
  rigorous smooth overlap forest credit and an exact modulus-448 extension.
  The new branch roster is legal and its split-three manifest is independently
  cross-checked. The full mask is still open. See `dom_work/phase4_27/PROOF.md`.
- New all-group forest, joint-grid and alternate branch ordering experiments
  are diagnostics only; no incomplete runs are credited as exclusions.

The historical whole-key count remains 54/64. The six-anchor key (63)
remains open. This checkpoint retains distinct meanings of conditional
mask exclusions, branch closures, and whole keys.
