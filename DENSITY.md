# The 7-smooth obstruction improved to 12/125

**Computer-assisted theorem.** A finite family of distinct admissible 7-smooth moduli misses at least $12/125$ of the integers. Thus in a cover the remaining moduli contribute at least $12/125$ to the reciprocal sum. Run `python3 density.py` using Python 3.10+ and GNU C++17 with 128-bit integers. No data files or other packages are needed.

**Proof.** Use the [same normalization and tail estimate](SMOOTH.md) to obtain 13,700 masks modulo 720 and an upper cost of $68392/10^{12}$ for all $M>2\cdot10^{10}$. Branch on the moduli in [Grid26.cpp](Grid26.cpp), extending the list with [Grid44.cpp](Grid44.cpp) for any failed root. Each search starts from the initial mask. The periods $Q$ are 907200 and 381024000, respectively. Every one of the finitely many remaining admissible moduli is either already assigned or included in the following upper bound.

Let $L$ be the current period. Project a modulus $M$ onto $d$ such that $d\mid M$, $d\mid Q$ and $\gcd(M,\mathrm{lcm}(d,L))=d$. Within a selected residue modulo $d$, every live cell modulo $\mathrm{lcm}(d,L)$ loses a fraction $d/M$ by the Chinese remainder theorem. For a group with common projection, let $v$ be the sum of these fractions rounded up individually to multiples of $10^{-12}$. If $b_1\ge b_2$ are the two largest counts of live points in distinct residues modulo $d$, the total loss in units of $1/Q$ is at most

$$
b_1\min(1,v)+b_2\max(0,v-1).
$$

Indeed any residue absorbs at most one unit. If the next modulus equals $d$ and its chosen residue has count $b<b_1$, the upper bound improves to $b+(v-1)b_1$.

Use $d=\gcd(M,Q)$ up to a storage limit. For larger projections use $d=\gcd(M,L_j)$ up to the last suitable depth $j$, then freeze an upper bound using the maximum at that depth. This is valid because $\mathrm{lcm}(d,L)$ divides $L_j$ before the change and live sets only shrink afterwards. For early cutoffs use separate maxima at periods 720 and then 5040. Each change replaces the previous charge.

[TwoLargest.lean](TwoLargest.lean) verifies the group bound for an arbitrary list of live positions with $L$ in that lemma taken to be the common refined period. For a lift count $Q$ the theorem uses the integer volume $z=\sum_M Qd/M$. It bounds the number of deleted lifts by $u_1\min(Q,z)+u_2(z-Q)_+$. It allows ties, repeated positions and arbitrary common factors. The tree traversal and its inputs remain external.

Signed intersections update live counts exactly. At each node prune if the free count minus the upper costs reaches $12Q/125$, or use the corresponding bound for a fixed next choice. Test every other orbit using the digit criterion from the normalization, with an independent signature check. A depth or node limit without a certificate counts as failure. The driver requires success on every initial mask. This computation is separate from the [Lean proof](ProfileDensity.lean) of $0.0334745$ for all placements and $12/125$ for the five outer profiles.
