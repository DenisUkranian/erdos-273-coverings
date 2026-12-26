# Erdős #273 · covering systems with moduli p − 1

**Partial results. The full question remains open in this project.**

Can one residue class for each of finitely many distinct moduli $p-1$, with $p$ prime and $p\ge5$, cover all integers? [Problem statement](https://www.erdosproblems.com/273).

## First verified bound

For **every** choice of residues for $4,6,10,12,16,18,30,42$, at least **1510 of the 5040 residues** survive. See [the Lean theorem](Core.lean) and [the eight rows of the certificate](Prices.lean).

Write $x=r+6t$. The class modulo 6 removes one row. In each remaining row write $a,b,c$ for the indicators that the classes modulo $4,10,16$ have the parity of $r$, and $i,j,k,l$ for the indicators that the classes modulo $12,18,30,42$ agree with $r$ modulo 6. By the Chinese remainder theorem, the number of survivors is at least

$$
(8-4a-c-4i)_+(3-j)(5-b-k)(7-l).
$$

Indeed these are the numbers of available choices of $t$ modulo $8,3,5,7$, respectively, using a union bound within each coordinate. The eight rows of the certificate correspond to the parities of the first three classes relative to the class modulo 6. Each gives two lower bounds for twice the product, one per parity, minus four penalties for $i,j,k,l$. Each penalty occurs at most once. Two rows have the first parity and three the other. Subtracting all four penalties leaves at least 3020. Division by two proves the bound.

## Verification

Run `bash check.sh` with Lean 4.19.0. Only the standard library is needed. The script rebuilds the proofs and prints their axiom dependencies. The theorem quantifies over arbitrary residues. No computational estimates for larger moduli enter it.
