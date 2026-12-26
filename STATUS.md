# Verification status

The question remains open in this project.

| Claim | Verification |
|---|---|
| The 7-smooth part misses more than $1/300$ | Lean |
| Prime incidence inequality for irredundant covers | Lean |
| 871 holes at the optimum on the admissible divisors of 5040 | Exhaustive Python calculation |
| The 7-smooth part misses at least $12/125$ | Python and C++ enumeration |
| Fifteen distinct largest prime factors above 103 are necessary | Conditional numerical argument, outside Lean |
| Fifteen such factors in every irredundant subcover imply at least 2,169 moduli with a prime factor above 103 | Lean implication |

## The 19-profile computation

This is a progress record. The historical numerical inputs have not all been derived in Lean or included in this repository. A profile records the parities of the residues for $4,6,10,12,16,18$ after normalization, with 1 for even and 2 for odd. Rows refine these six choices by fixing the initial ten residues.

The tracked list began with 4,299 rows in 19 profiles. The two batches after the 3,892-row checkpoint removed 208 and 96 rows with 58 in common. A further 85 rows and then row 7863 were excluded. This leaves **3,560 rows in 17 profiles**. Under the numerical assumptions, profiles 121111 and 121121 have no remaining row. Profile 121221 has 19. A surviving row does not establish that a cover exists.
