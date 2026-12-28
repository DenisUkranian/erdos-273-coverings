# Exact compact recurrence and source accounting

The compact recurrence is a separate numerical formalization lane. At the release cutoff the first **144 of 162** transitions, through prime 887, were checked unconditionally against the actual packed input and predecessor states. Each transition has 48 x 17 = 816 word comparisons, for 117,504 verified comparisons. The separate first145_known and first145_missing theorems check the first 145 literal source states (including the initial state), using only the standard Lean axioms. See the actual kernel logs.

The source-order and manifest files describe the frame construction. The small mass_checks files and the latest actual source registry are included. The full large literal tables and binary source payloads are not included in this excerpt: their original package hashes appear in the sibling archive_index/ARCHIVES.tsv. Replaying the source registry requires those matching actual frame modules and their checked Lean dependencies, not only the scalar ledger. The replay scripts are excerpts of the source construction and verification workflow; they are not a substitute for the full data.

18 transitions remain at this cutoff. No theorem asserting the complete 162-stage source ledger, or a solution to Problem 273, is claimed here.
