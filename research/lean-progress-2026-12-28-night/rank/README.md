# Key 63: exact rank-sensitive projected-capacity obstructions

**Status:** the full six-anchor case of Erdős Problem 273 remains open.
These are rigorous conditional necessary conditions for any hypothetical
cover, not a proof of nonexistence, a completeness percentage, or an
end-to-end Lean verification.

Let the six inner anchors be 11, 13, 17, 19, 23, 29 and let exterior rank
mean the number of distinct prime divisors of the exterior part, all at
least 31. For the selected low-rank window below, each active exterior
pair may be projected to a mixed divisor, with `K` slots at each such
divisor; `D_K` is the resulting minimum number of unmatched pairs (Hall
deficit). No upper multiplicity assumption is imposed on the original
family outside the chosen window or on the high ranks. All exponents and
moduli outside the window remain allowed and are paid by the certified
bounds, including a complete infinite prime tail.

The fixed normalized inner mass is
`M = 22775667648587 / 10^15`.
All estimates in the table use scale `10^15`. The window is
`q = maximum exterior prime <= 2^29`, original modulus `m <= 2^287`, and
selected ranks `2,...,r-1`. Ranks `r` and higher have arbitrary multiplicity
and are charged directly. The bounds include all other exterior primes,
large moduli, missing arithmetic grid mass and the analytic infinite tail.

| Capacity K | Direct ranks r and above | Worst coherent upper loss | Reserve | Forced deficit | Ordinary inner density lower bound |
|---:|---:|---:|---:|---:|---:|
| 3 | 7 | 22746716720685 | 28950927902 | D_3 >= 1 | 936009012 |
| 5 | 8 | 22738706567942 | 36961080645 | D_5 >= 1 | 1194984309 |
| 5 | 9 | 21559707076597 | 1215960571990 | D_5 >= 16 | 125622454 |
| 5 | 10 | 21176446568342 | 1599221080245 | D_5 >= 20 | 2207121205 |

These ordinary densities refer to separate guaranteed sets of inner points;
their intersection is not asserted. In particular, the first row excludes
three-slot projected capacity uniformly on that low-rank window even with
all ranks >=7 unrestricted. It does not exclude the forced overcapacity.

## Proof organization

- `COMBINED_ADAPTIVE_CAP.md`: combined convex adaptive kernel and a strict
  prefix improvement, including proof of global increasing supermodularity.
- `COMBINED_ADAPTIVE_CAPACITY_K5.md`: exact mixed/pure separation and full
  all-prime interval computation, including earlier conditional K5 result.
- `COMBINED_ADAPTIVE_RANK_WINDOWS.md`: exact matched cap schedule, direct
  higher-rank charge and normalized-mass layer correction; earlier row proof.
- `COMBINED_ADAPTIVE_RANK8_ROW8_GATE.md`: latest actual row8 72-phase
  refinement and three-extra-prime wheel gate. All 151 coherent cases
  verified in the latest table.
- `COMBINED_ADAPTIVE_RANK7_K3.md`: extension to K3 and rank 7.

The original fixed-cap row and phase information and higher-rank recurrence
are inherited from the Fast_UA and Key63_Ranks source packets, identified in
`DEPENDENCY_SHA256SUMS`. The new component does not silently replace or
independently prove those prerequisites. The latest row8 refinement is
precedented by the exact 18/36 phase argument in `joint/Joint71.md` of that
packet. Ordinary density conversion uses the same certified inner density
cap and weighted deficit unit as that packet.

## Reproduction / scope

`source/` contains exact source programs and independent checks. The
compact `ledger/` contains all phase-coherent final rows, independent
verification summaries, represented smooth histogram, and same-weight
wheel transfer receipts (compressed). Full all-prime arithmetic ledgers
and generated phase matrices are reproducible from source; their hashes
are pinned in `GENERATED_SOURCE_SHA256SUMS` rather than storing their large
raw generated copies in this directory. `REPLAY.md` explains dependencies
and command order. All arithmetic proofs use checked integers/Fraction;
the source arrays are numerical certificates, not Lean theorems.
