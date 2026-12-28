# Stronger rank-8 localization, actual row8 phases and triple wheel

This exact result is conditional on the verified Fast_UA inner certificate
and the external_key63_ranks source, with all arbitrary higher ranks and
unrestricted moduli outside the selected low-rank window still allowed.
It is NOT a full proof of impossibility for key63.

Use the mathematical theorem and exact matched shifted-cap K5 coarse
arithmetic in COMBINED_ADAPTIVE_RANK_WINDOWS.md. Two source-specific
strengthenings, rather than another cap/threshold optimization, turn the
previous negative r8 result into a strict reserve.

## Exact row8 phase refinement (all 72)

External joint/Joint71.md §combination and joint/check71.py explicitly
justify the local row8 normal form. The fixed five classes are
 (4,0),(6,1),(12,3),(10,0),(16,2).
In this particular branch complete.subcases uses evenbound(3), with classes
18 and 36 both even. Missing classes may be added. If the 36 class is
absorbed by 4 or by the chosen 18 class, moving it to any residue l=2 mod4
with l mod18 distinct from that of the 18 class merely increases coverage
and retains the evenbound assumptions. Normalization of the five core
classes preserves parity. Thus it suffices (and is required in this proof)
to take all r even mod18 and l=2 mod4 mod36 with l mod18 != r: exactly72.
The lower mass before exterior distortion, 24174286928353/10^15 for row8,
is unchanged and applies uniformly to every modified normal form. The
submeasure is supported outside the actual 18/36 classes, so its previous
24-cell profile can be refined by excluding these actual classes.

`combined_adaptive_row8_phase_matrix.py` generates each phase's six
24-cell profiles by the already certified strip13.weights compression on
these seven literal classes (none divisible by7). Existing 79 other rows
untouched. For each q<=251, compute variable-price shifted upper with this
actual profile using original raw 24-cell multi.log table, same row mass
normalization M/m8, and exact cap-slope source recurrence. Take min with
old verified row8 upper separately at each shift; both apply to this
phase. This is not comparing independent unrelated rows. Replace generic
row8 by 72 distinct phase records, total151 cases. `...phase_compare.py`
keeps each branch through its full mixed+pure+suffix base. The common
rank-hinge coefficient profile then uses the matching branch's SAME
24-vector and mass; max over151 only after all costs added.

Independent audit `combined_adaptive_row8_phase_audit.py` explicitly
enumerates x mod720, actual deleted class cylinders, then compresses each
axis by independent literal residue-sums (not the source reshape routine).
All72×6 exact profile matrices match. Checks 42984 actual shifted prices
for seven selected q across all72 phases by exact Python integer arithmetic.
All actual source matrix entries generated checked 64-bit with asserted
bounds; full base/rank computations exact. No assumption that one phase
optimizes multiple stages; each phase separately uniform over original
admissible families.

## Triple wheel refinement of retained histogram (all outer shifts)

The original H(n) max over unit shifts b mod105 counts smooth d|n surviving
3,5,7. For any actual exterior v q^a, v and q have all prime factors>=31,
so b=v q^a is a unit mod the enlarged wheel
  105 * 11 * 13 * 17 * 19 * 23 * 29 = 3234846615.
For each additional wheel prime ell, the bad divisor condition is one
nonzero residue class d mod ell (namely -1/(2b)); the prime 2 d v q^a+1
is always >ell, so divisibility never falsely rejects a possible prime.
Actual b choices in distinct CRT coordinates may be arbitrary. For each
base shift r mod105, let A be the list of divisors d|n passing the base
wheel. For ell, let B_ell(a)={d in A:d mod ell=a}, a=1..ell-1. Compute
exact cardinalities of first three (11,13,17) bad union by inclusion-
exclusion, minimize over all allowed residues (not assume independence).
For later ell=19,23,29, for each possible a, remove at least
  max(0, |B_ell(a)|−sum_{j earlier} max_b |B_ell(a)∩B_j(b)|)
previously unremoved divisors, by the union bound. Take min over a and
add to the established lower union. Also take max with single-wheel min
bad counts, independently valid. Thus subtract this union lower from
|A|, then maximize across all 48 base unit shifts. This is a uniform upper
H'(n)<=H(n) on eligible smooth divisors for every actual exterior shift,
including all powers, every rank, and any joint residue assignment.
The producer implements exact triple via counts/triple intersections and
safe pruning by lower union already; if a wheel has an empty bad residue,
minimum set union can choose it. No probabilistic or asymptotic sieve
assumption enters.

For n<=10^9, enumerate every 29-smooth n and its distinct actual divisors;
use same original downward cap-law weight, sequentially rounding each
local factor then dividing by n exactly as H_cell.cpp. For each state with
old H>8 and H'<H, replace this SAME weight from 24-bin old H to H'. All
other states (including all n>10^9, even the remaining original n<=10^14
represented grid), and the entire original missing first moment delta,
keep their full previous upper. The exact aggregate direct transfer file
H_cell_extra_triple_1e9.log includes 193571 tested smooth n, 175034 changed
states and first-moment downward improvement 44040335099347224/10^18.
Each aggregate subtraction checks available original bin weight; total
represented weight is preserved. This is only an upper-gate improvement,
not excluding a single actual modulus or smooth valuation state.

Independent bitset audit explicitly enumerates literal divisors d (not
residue multiplier recurrence), brute OR of all first-three bad residue
sets, then independent bit-count pair overlaps for the later wheels.
Exact old and new H and original rounded weight agree on all260 sampled
states (202 strict improvements), including small/large extremes.
Full source arithmetic exact integer and same-row rank accumulator exact.

Pure common histogram bound uses the preceding exact two-extra-prime
version (11,13 plus single later), which is weaker and therefore valid.
All source q-specific original shifted hinge rows unchanged. Rank surcharge
uses the stronger triple wheel replacement in the SAME already aggregated
monotone G profile with same activation-index rounding proof. This is
valid since only substituting smaller true upper H' before evaluating
convex/nondecreasing aligned source profile, not subtracting from an
unrelated hinge bound or clipping before alignment.

## Exact final results

All selected low ranks 2..r−1, q<=2^29, m<=2^287 are candidates for K=5
projection slots. Outside: all higher ranks arbitrary direct, all other
primes and large moduli paid completely as in external rank package. The
adaptive correction only q<=251 and exact same cap law. Full unbounded
suffix and all missing sources as earlier rank-window proof. Density scale
10^15, normalized mass M=22775667648587.

The 151 coherent base-case maximum is 20987049882050, reserve1788617766537.
Final exact coherent totals (same full phase branch and outer cap):
 - r7 total26272738758615, gap−3497071110028 (fails);
 - r8 total22738706567942, gap **36961080645**;
 - r9 total21559707076597, gap **1215960571990**;
 - r10 total21176446568342, gap **1599221080245**.
Worst branch index8 is row8 first even phase in all four comparisons.
By external weighted deficiency inequality (2), for a hypothetical covering:
 - ranks2..7: D5>=1 on ordinary inner density >=1194984309/10^15.
 - ranks2..8: D5>=16 on ordinary inner density >=125622454/10^15.
 - ranks2..9: D5>=20 on ordinary inner density >=2207121205/10^15.
These are separate guaranteed sets; no assertion they coincide. The r8
result uses complete arbitrary ranks >=8 and does not assume their capacity
bounded. The unresolved task is universal upper on weighted low-rank
projection excess R, or a different definitive obstruction. The negative
rank7 estimate says only that this current criterion is insufficient.

Files: combined_adaptive_row8_phase_matrix.py, independently audited
phase data JSON and source comparator, phase surcharge exact log,
H_cell_extra_wheel.cpp, H_cell_extra_triple.cpp, exact selected-state
transfer logs and independent bitset sample verifier, full row data and
matched prior proof archive. Earlier rank tier L-hypothesis experiments
failed to close r8 without this source-specific improvement and are not
used in this strict theorem.
