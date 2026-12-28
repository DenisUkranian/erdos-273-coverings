# Smooth-mask inner bounds: verification checkpoint

This is a partial Lean source release for Erdős problem 273. It records the
finite smooth-mask certification work; it is not a proof of the full Erdős
problem, and it is not a self-contained reproduction archive.

## Exact status

The normalization produces 13,700 distinct 720-cell masks. At this checkpoint,
13,566 of these masks have individually kernel-checked actual smooth-family
residual bounds. The remaining 134 have not been counted as Lean-certified.

The accounting is:

| Certificate class | Distinct masks |
| --- | ---: |
| One-node certificates | 12,616 |
| Shallow trees | 757 |
| Medium trees | 153 |
| Earlier signed deep trees | 6 |
| New signed or compressed grouped actual theorems | 34 |
| **Total** | **13,566** |
| Outstanding | 134 |

The 34 new theorem identities and integer floor numerators are listed in
`metadata/new-actual-theorems.tsv` and its JSON equivalent. Each numerator is
scaled by 1,000,000. The set is deduplicated by mask identifier; in particular,
a grouped replay of an already certified mask has not been counted again.

The individual theorems were compiled in Lean 4.19.0. Their reported axioms are
`propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` was reported in the
completed checks. The generated `metadata/NewSignedActualRegistry.lean` is the
dispatch source for the 34 individual theorems. The dispatcher has not itself
been compiled at this checkpoint and should not be mistaken for a checked
certificate of the aggregate count.

## Mathematical scope and source chain

The actual theorem is an inequality of the following shape, with explicit
hypotheses on the common period and the admissible family:

```text
2 * axisProd fs * floorNumerator
    <= 1000000 * actualResidual (2 * axisProd fs) (rowWord maskId) xs
```

Here `rowWord` denotes the literal normalized mask, `xs` is a distinct-label
admissible pure smooth family, and the period is required to be a multiple of the
specified certificate period. The actual theorem is stronger than a numerical
charge check in isolation: it uses the original-family/finite-mask bridge,
certified inventory and arithmetic tail bounds, exact projection counts, the
branch orbit theorem, and recursive leaf/prune soundness.

The representative source chain is:

1. `SignedCylinderExpansion`, `SignedFoldedFiber`, `SignedFoldedFast`,
   `SignedFoldedVector`, and `SignedFoldedGuard` check exact signed-cylinder
   projection vectors and their top-two bounds against the literal state.
2. `SignedDirectState`, `SignedRawStateBound`, `SignedComputedRow`, and
   `SignedComputedRows` connect the computed integer vectors to actual residue
   counts and a semantic state. The computed-row representation avoids storing
   the entire vector as a source literal.
3. `SignedRawLeaf`, `SignedRawForced`, `SignedRawFast`, and
   `SignedRawGood` establish sound leaf and forced-prune inequalities.
4. `SignedChargeCompact`, `SignedChargeCompact26`, and
   `SignedChargeCompact26Lookup` prove that deleting precisely zero-weight fee
   terms from the fixed inventory leaves the total charge unchanged.
5. The grouped checker (see the sibling `grouped/` source release) verifies
   each actual compressed state, ancestor path, orbit representative, branch
   coverage, child link, and forced cut, and assembles the recursive result.
6. `ActualSmoothTree.actual_tree_floor` transfers the checked conclusion to
   the actual literal mask and any admissible family satisfying the period
   hypotheses.

A source example of the whole chain is provided for mask 5041 and mask 4620
under `examples/`. Their recorded kernel checks are included, with the exact
theorem names in their source. These are representative proofs, not just
floating-point margins.

## Replay

Use Lean 4.19.0. To replay one representative, first restore the complete
matching dependency source and literal registries, and build their imports.
The packages and their SHA-256 fingerprints are recorded in
`metadata/omitted-bundles.sha256`; `metadata/archive-coverage.tsv` maps each
of the 34 new identities to a matching completed source bundle.

The published excerpt deliberately omits the complete normalized mask registry,
the large inventory data modules, the full trace data, the full set of proof
modules, and all compiled .olean files. The import names not supplied directly
in this directory are recorded in `metadata/external-imports.txt`; some are
provided in the sibling grouped or other source sections. A fingerprint
identifies an omitted file but is not a substitute for obtaining that file.

After the dependency sources have been restored and compiled, use a Lean
search path including the directories containing the restored modules and
the checked modules from this release. For example, from this directory:

```sh
export LEAN_PATH="$PWD/lean:$PWD/../grouped/lean:$RESTORED_LEAN_PATH"

cd examples/5041
export LEAN_PATH="$PWD:$LEAN_PATH"
lean -o SignedTreeStatic5041.olean SignedTreeStatic5041.lean
lean -o SignedGroupedCompressed5041.olean SignedGroupedCompressed5041.lean
```

For mask 4620 substitute its directory and module names. Successful checking
prints the theorem's axiom list. Repeat the build from source, rather than
trusting a precompiled object or the included log. After restoring the complete
34 source bundles and compiling their modules, the dispatch source can be
checked as a separate step.

No full problem closure or complete formal classification is asserted by this
checkpoint. The 134 outstanding smooth-mask certificates and any remaining
outer mathematical/proof-integration obligations must be completed separately.
