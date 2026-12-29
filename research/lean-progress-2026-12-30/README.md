# Verified advance: uniform inner residual and Source227

**Status: a complete Lean theorem for the actual 7-smooth inner baseline; substantial verified components and numerical evidence for the next source-density step. Erdős Problem 273 remains open.**

## 1. Completed actual uniform 0.096 theorem

The theorem `EP273.ActualUniformBaseline.actual_uniform_096` asserts, for every reduction row `id < rowCount`, every positive common period of the specified form, and any pairwise-distinct legal noncore 7-smooth residue classes satisfying `actualOK`:

```
commonPeriod fs * 96000 ≤
  1000000 * actualResidual (commonPeriod fs) (rowWord id) xs
```

The complete source-coverage theorem and the even-period version passed Lean 4.19.0. The printed axiom sets contain only `propext`, `Classical.choice` and `Quot.sound` (or subsets). The incremental build checked 3,459 previously missing modules from a 17,758-module original plan; 14,299 historical compiled dependencies were reused. This is not a fresh clean rebuild of every historical dependency. The proof-only delta includes 796 overrides, exact source and output hashes, the final theorem and logs.

- [Inner baseline proof delta](EP273_Inner096_Lean_Proof_Delta.zip)
- [Final theorem statement](ActualUniformBaselineFinal273.lean)

## 2. Source227: numerical target and new kernel-checked bridge

The target is the safe capped source mass **0.012533733135746008**, a different quantity from the 0.096 smooth residual.

| Check | Verified result |
|---|---:|
| Original numerical decision trees reproduced | 13,700 / 13,700 |
| Original replay visits | 4,050,455 |
| Difficult mask 4961, direct target, no additional reserve gain | 795,788 visits; depth 34 |
| Difficult mask 4826, direct target, no additional reserve gain | 1,256,831 visits; depth 35 |
| Original literal source roots, Lean kernel verification | 13,700 / 13,700 |
| Root 0 numerical arithmetic pilot | 41 batched price blocks and final signed-count comparison |

For every legal hypothetical covering family, the verified `Source227RootCover.actual_source_root` reduces it to an original source root and a normalized pairwise-distinct noncore residual family. The theorem uses the actual root residues, not a presumed numerical density. All 137 roster blocks were checked and the registry and cover bridge passed.

The new verified component archive includes exact weighted group debit and signed CRT counts; the literal CRT mask and arbitrary-depth raw prime-power guard and Haar geometry; sparse fee and grouped force checkers; exact monotonicity of the stage price under componentwise dominance; and matrix and payment certificate checkers. On a 100-root computational pilot, 25,116 potential price components were reduced to 3,923 selected components by exact sparse provenance and dominance. This pilot is numerical evidence, not an end-to-end proof.

The root 0 numerical pilot proves an exact conditional arithmetic gate in Lean: price 51,805,744,135,838,844 < weighted lower count 57,196,225,897,498,800, strict margin 5,390,481,761,659,956. The supplied raw payment and profile tables still require global semantic verification.

- [Verified source components and audit logs](EP273_Source227_Verified_Components.zip)
- [Root 0 arithmetic pilot sources](EP273_Source227_Root0_Numeric_Pilot.zip)
- [SHA-256 checksums](SHA256SUMS)

## 3. Remaining proof obligations

The source target is independently reproduced numerically; its full end-to-end Lean theorem is **not yet proved**. Complete actual matrix and allocation receipts, the actual tree checks and their semantic assembly must be supplied. All generic checker lemmas have explicitly stated premises. The unrestricted mixed exterior bound remains an independent mathematical obligation and the full problem is open.

The linked archives are incremental source packages, requiring the existing project dependency trees; they are not advertised as standalone build systems. All public status claims distinguish kernel-checked results, conditional checker theorems, numerical reproduction and open problems.
