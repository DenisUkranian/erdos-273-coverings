# The 7-smooth obstruction improved to 481/5000

**Computer-assisted theorem.** A finite family of distinct admissible 7-smooth moduli misses at least $481/5000$ of the integers. Thus in a cover the remaining moduli contribute at least $481/5000$ to the reciprocal sum. Run `python3 density.py` using Python 3.10+ and GNU C++17 with 128-bit integers. No data files or other packages are needed.

**Proof.** Use the [same normalization and tail estimate](SMOOTH.md) to obtain 13,700 masks modulo 720 and an upper cost of $68392/10^{12}$ for all $M>2\cdot10^{10}$. Branch on the moduli in [Grid26.cpp](Grid26.cpp), extending the list with [Grid44.cpp](Grid44.cpp) for any failed root. Each search starts from the initial mask. The periods $Q$ are 907200 and 381024000, respectively. Every one of the finitely many remaining admissible moduli is either already assigned or included in the following upper bound.

Let $L$ be the current period. Project a modulus $M$ onto $d$ such that $d\mid M$, $d\mid Q$ and $\gcd(M,\mathrm{lcm}(d,L))=d$. Within a selected residue modulo $d$, every live cell modulo $\mathrm{lcm}(d,L)$ loses a fraction $d/M$ by the Chinese remainder theorem. For a group with common projection, let $v$ be the sum of these fractions rounded up individually to multiples of $10^{-12}$. If $b_1\ge b_2$ are the two largest counts of live points in distinct residues modulo $d$, the total loss in units of $1/Q$ is at most

$$
b_1\min(1,v)+b_2\max(0,v-1).
$$

Indeed any residue absorbs at most one unit. If the next modulus equals $d$ and its chosen residue has count $b<b_1$, the upper bound improves to $b+(v-1)b_1$.

Use $d=\gcd(M,Q)$ up to a storage limit. For larger projections use $d=\gcd(M,L_j)$ up to the last suitable depth $j$, then freeze an upper bound using the maximum at that depth. This is valid because $\mathrm{lcm}(d,L)$ divides $L_j$ before the change and live sets only shrink afterwards. For early cutoffs use separate maxima at periods 720 and then 5040. Each change replaces the previous charge.

[TwoLargest.lean](TwoLargest.lean) verifies the group bound for an arbitrary list of live positions with $L$ in that lemma taken to be the common refined period. For a lift count $Q$ the theorem uses the integer volume $z=\sum_M Qd/M$. It bounds the number of deleted lifts by $u_1\min(Q,z)+u_2(z-Q)_+$. It allows ties, repeated positions and arbitrary common factors. The tree traversal and its inputs remain external.

Signed intersections update live counts exactly. At each node prune if the free count minus the upper costs reaches the target density times $Q$, or use the corresponding bound for a fixed next choice. Test every other orbit using the digit criterion from the normalization, with an independent signature check. A depth or node limit without a certificate counts as failure. The driver requires success on every initial mask. This computation is separate from the [Lean density proof](Smooth20.lean) of $88506643/1764000000$ for all placements and [the bound](ExtraSavings.lean) of $0.097760214$ for seven profiles.

## Exact verification totals

| Target | Depth | Projection limit | Roots certified | Vertices on successful trees |
|---:|---:|---:|---:|---:|
| 0.097 | 26 | 1260 | 13698 | 61275 |
| 0.097 | 44 | 2520 | 1 | 20214 |
| 0.0962 | 44 | 2520 | 1 | 662171 |

The last normalized mask has residues $(0,1,0,3,2,5,5,9,6,2)$ for the ten initial moduli in increasing order. It has zero-based index 5512 in this enumeration and ID 1634 in [the historical ledger](ledger.tsv). Its tree was rerun from the root with a limit of 1,800,000 vertices. The lower target suffices for the common bound. No optimality is asserted for this mask. The first two lines use a limit of 80,000 per root.

Run `python3 density.py --quick` for the earlier $12/125$ result. It checks 13,699 roots at depth 26 with 35,802 successful vertices, then one at depth 44 with 70,794 vertices.
