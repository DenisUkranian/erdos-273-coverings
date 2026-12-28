# Conditional all-group forced lookahead for EP273 d26

This is an exact optimization of the native d26 smooth-core replay. It is
not a standalone Lean certificate of the four entire trees or a solution
of EP273.

## Local theorem

At any node let (L) be the period of the surviving set (S); all counts
below are in the common period (Q=907200). Let (T=10^{12}). For
a group of projected modulus (n), write

[
 b_s=|S\cap\{x:x\equiv s\pmod n\}|,quad
 U_n=\begin{cases}v_n b_{(1)},&v_n\le T,\\
 T b_{(1)}+(v_n-T)b_{(2)},&T<v_n<2T.
 \end{cases}
]

Here order statistics include ties. These are the original union charges:
each source credit is a nonnegative ceiling of (Td/m) for a source
modulus (m) projected to (d=n), and the mass per projected residue is
at most (T). If a compulsory actual modulus (a) is assigned residue
(r), its exact covered count is (c_r=b^a_r); its own remaining group
charge is bounded by ((v_a-T)\max_{u\ne r} b^a_u). All other active
groups may instead be charged on the restricted live set

[
 S_r=S\setminus\{x:x\equiv r\pmod a\},
 \qquad b^{n,r}_s=b^n_s-|S\cap\{x:r\pmod a,s\pmod n\}|.
]

This count identity is exact. If (r,s) are CRT incompatible, their
intersection is zero. Otherwise the simultaneous residue is (z) modulo
(l=\operatorname{lcm}(a,n)). The intersection is a live-cylinder count
on (l). If not available in the active group arrays, set
(d=\gcd(l,L)). Every active residue (t\equiv z\pmod d) in ([0,L))
extends to exactly (Q/\operatorname{lcm}(l,L)) residues in the
intersection, giving the exact fallback used by the literal solver.
This also explains why, when an active group for (d) is available,
the intersection equals its corresponding count divided by (l/d).

The new loss budget is formed by charging the forced class once, adding
the restricted own-group remainder, adding the new group charges, and
keeping all frozen and omitted charges unchanged. Relative to the old
margin the improvement is

[
 D_a(r)+\sum_{n\ne a}\left(U_n-U_n(S_r)\right),\quad
 D_a(r)=U_a-Tc_r-(v_a-T)\max_{u\ne r}b^a_u .
]

Every term is nonnegative. The union estimate on the smaller set avoids
double-crediting different overlaps. A lower bound valid for every
residue (r) may close the node directly. Otherwise each residue with a
sufficient margin may be pruned individually. This needs no assumption
of independent residue classes.

### Later compulsory modulus

A future compulsory (a), rather than the next scheduled branch, may
be selected for the same local inequality. A projected group source
with projection modulus (n) remains eligible for restricted charging
provided its original projection is still valid on
(K=\operatorname{lcm}(L,a)). The original inventory records a last
eligible prefix horizon (R_j) for every projected component. Hence
(K\mid R_j) is a sufficient check, because

[
 L'\mid R_j,\quad \gcd(m,\operatorname{lcm}(n,R_j))=n
 \implies \gcd(m,\operatorname{lcm}(n,L'))=n .
]

If a group has any active component whose horizon fails this test, the
future lookahead keeps its entire old fee. Its own compulsory class
may still be charged exactly: all projected classes in the same
residue are erased by the actual class (the other projections retain
their parent-period bound). Thus the future score is conservative.

The implementation only invokes the full future lookahead when a
cheap top-residue test is favorable, or for the first three future
moduli. Failure of this test simply loses a potential pruning benefit;
it never proves a branch.

### Identical live states

The optional memo version stores only successfully solved states.
At equal depth, the remaining compulsory moduli and active group
inventory are identical. Exact equality of the live set, together
with a no-larger current frozen fee, implies no weaker lower estimate
for every future residue assignment. Future fee transfers are equal
at equal live states; the special full fee reset at depth 4 erases any
old difference. Thus the stronger solved state may be reused. Hashes
are only lookup keys: exact equality is checked on the complete
fundamental period by reconstructing the previous live set. No
hash-only correctness assumption is used.

At a node, distinct choices whose current class count is zero all
leave the live set unchanged. The zero-coverage class contributes no
loss, the compulsory source is consumed exactly once, and the active
inventory is the same. Consequently once one such child is solved,
all remaining zero-coverage choices can be skipped. Future orbit
representative choices are merely a symmetry reduction of universal
residue assignments, not a restriction of the theorem.

## Replays

The supplied K/inst is the original root case input for the four masks.
The original d26 branch order, weight inventory, signed CRT live-count
updates, frozen fees, threshold and compact canonical representative
policy are unchanged. All counts and fees are integers. C++ assertions
remain enabled (NDEBUG is prohibited). With FAST omitted, original
orbit crosschecks also run. The fast benchmark used FAST, so the
original canonical orbit reduction is an inherited dependency.

```sh
./replay.sh
```

Logs record the results. The four original native node counts were
16914, 15803, 14004 and 10838 respectively. The all-group literal
lookahead alone gives 6529, 6126, 5128 and 4459; the future compulsory
lookahead further reduces these to 5346, 4859, 4370 and 4062.
The native optimization completes the same four numerical root
thresholds, without changing the theorem assumptions. It is not a
claim of lower counts for all 138 masks.

## Lean bridge

GroupedForcedLookahead.lean depends on existing project modules
PeriodicForcedPrune and PeriodicNodeBound. It formally proves the
count identities, CRT compatibility, residual equality, projection
horizon inheritance and the exact conditional charge-to-density
theorem. GroupedForcedLookahead.log is the Lean 4.19 kernel replay.
The listed axioms are standard (propext, Quot.sound, Classical.choice),
with no sorryAx. The four optimized native trees themselves have not
yet been translated into individual kernel certificates.

The zero-state equivalence is also kernel-checked:
`ZeroForcedState.lean`, theorem `zero_choices_residual`.
Its axiom log contains only propext and Quot.sound. The memo/native
implementation and these general local lemmas are deliberately not
presented as an end-to-end kernel proof of the optimized trees.

The final native memo variant (with zero-coverage collapse) has
5049, 4531, 4046 and 3918 nodes, respectively. All four return PASS.
The memo equality cache had zero hits in these replays.
