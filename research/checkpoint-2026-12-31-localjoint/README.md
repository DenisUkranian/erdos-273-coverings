# Local joint mass certificate through prime factor 61 — 31 December 2026

**13700/13700 normalized masks** pass a new exact branch-local joint certificate for all admissible moduli whose greatest prime factor is at most 61. No cap on smooth or exterior exponents, exterior rank, or residue choices is imposed. This supersedes the five open cases at cutoff 61 in the earlier noon checkpoint, not the unrestricted problem.

The replay uses the local exact lower smooth mass on each branch and estimates the exterior loss on the same branch source. The final comparison uses an exact convex stop-loss threshold. No inherited global per-mask smooth-floor table is needed. The analytical mask normalization and distortion/co-centering source theorems remain inherited; the new computational solver is not yet formalized end to end in Lean.

Full fresh replay: 13,700 successful masks, 46,697 nodes, 32,997 edges, 29,363 branch-local exterior evaluations, no failed masks. A second compilation of the portable source without the unused smooth-floor table reproduced byte-identical results. The package includes the exact B36 exterior source and directed coefficients, generator, solver and full replay, as well as the separate arithmetic/roster audit for formerly difficult mask 4826.

- [Download the exact source and certificate package](EP273_Key63_AllRanks_Through61_LocalJoint.tar.gz)
- [SHA256SUMS](SHA256SUMS)
- [Earlier noon checkpoint](../checkpoint-2026-12-31-noon/README.md).

**Status:** unrestricted Key 63 and Erdős Problem 273 remain OPEN. The unrestricted conditional mask registry (3,727/13,700) is not altered by the finite-prime-support result.
