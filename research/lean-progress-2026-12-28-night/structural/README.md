# EP273: structural estimates and native smooth-core acceleration

This directory records partial results. The unrestricted problem is open.

* `unary_internal/` establishes actual-source unary payment, adaptive
  high-component debit, heterogeneous support prices, and simultaneous
  necessary high-axis/internal-support conditions. It uses the
  inherited aligned 80-row inner mass receipt and the explicitly
  included numerical upper envelopes. It does not prove the existence
  of a universal positive region excluding all remaining legal families.
  Exact rational/integer arithmetic was independently checked; the
  inherited source tables are not rebuilt by this package.
  See `unary_source273/PROOF.md`.
* `grouped_prune/` proves local conditional all-group counting and
  density-bound identities in Lean 4.19, including exact equality of
  zero-coverage branch residuals. The native C++ replays establish
  unchanged numerical d26 root thresholds with 63.8–71.3% fewer nodes
  on four selected masks. They are native arithmetic certificates,
  not complete Lean kernel certificates of these four optimized trees.
  See the local README for assumptions, proof and replay.

All files are English-only. No binaries, .olean files, private links,
or unreplayed proof claims are included. The SHA256SUMS files record
the source and replay receipt identity.
