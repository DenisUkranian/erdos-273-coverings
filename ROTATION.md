# One arbitrary prime beyond 7

**Theorem.** Fix any prime $q>7$. Any finite family of distinct eligible moduli supported on $2,3,5,7,q$ misses more than $1/1000$ of the integers, for every choice of its residue classes. In particular every cover uses at least two distinct prime divisors above 7, and at least 23 moduli with a prime divisor above 7.

**Proof.** Work on a common period $L$ divisible by $q$ and by $5040\\cdot945\\cdot10^7$. Let $U$ be the density missed by the 7-smooth classes. The [smooth estimate](Smooth20.lean) gives $U>0.05017$. Translation by the least common multiple of the smooth moduli permutes these holes and cycles the residues modulo $q$. Thus any class with modulus divisible by $q$ covers at most $U/q$ of the original period. This holds for every exponent.

Write each remaining modulus as $q^{e+1}s$ with $s$ even and 7-smooth. Even before testing primality of its successor, the sum of the reciprocals over this pool is at most
$$
\\frac{1}{q-1}\\cdot\\frac12
\\prod_{p\\in\\{2,3,5,7\\}}(1-1/p)^{-1}
=\\frac{35}{16(q-1)}.
$$
For $q\\ge47$ this is already less than $0.05017-0.001$.

For the smaller primes, charge the $k$ displayed labels only $U/q$ each, whether present or absent. Delete these labels and the listed composite-successor witnesses from the reciprocal pool. The last column is a lower bound for the combined deletion, rounded down separately for every term in units of $10^{-7}$.

| $q$ | Labels charged separately | Number deleted including these labels | Deletion in units of $10^{-7}$ |
|---:|---|---:|---:|
| 11 | 22, 66, 88, 198 | 319 | 1878293 |
| 13 | 52, 78, 130, 156 | 55 | 1486518 |
| 17 | 102, 136, 238, 306 | 19 | 999672 |
| 19 | 190, 228 | 11 | 789570 |
| 23 | 46, 138, 276 | 8 | 590833 |
| 29 | 58 | 3 | 316090 |
| 31 | none | 2 | 241935 |
| 37 | none | 1 | 135135 |
| 41 | 82 | 1 | 121951 |
| 43 | none | 1 | 116279 |

With $R$ the last column, the missed density is at least
$$
0.05017(1-k/q)-35/(16(q-1))+R/10^7 > 1/1000 .
$$
For example, the left side at 11 is $110623/110000000$. This proves the first assertion. An irredundant subcover must therefore have at least two prime divisors $7<q<r$. By [incidence](Incidence.lean) more than $(q-1)+(r-1)\\ge22$ moduli meet them. These moduli occur in the original family.

**Verification.** [Rotation](Rotation.lean) proves the uniform marginal by an injection. [Marginal](Marginal.lean) counts the uncovered points. [OneWheel](OneWheel.lean) uses finite geometric sums and verifies divisibility witnesses. [OneData](OneData.lean) contains all ten certificates, including the exponents, strict ordering and arithmetic. Completeness of a list of composite witnesses is unnecessary because omitting one only weakens the estimate. [OneExtra](OneExtra.lean) proves the density theorem. [TwoPrimes](TwoPrimes.lean) proves the factorization step and both conclusions for arbitrary signed residues. Run `bash check.sh` with Lean 4.19.0. No external calculation or profile hypothesis enters these proofs.
