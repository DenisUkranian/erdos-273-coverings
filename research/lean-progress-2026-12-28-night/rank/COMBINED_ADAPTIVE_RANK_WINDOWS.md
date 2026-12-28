# Key63 rank-window improvement with matched shifted caps and row masses

Conditional on the exact Fast_UA inner certificate and external_key63_ranks
source package, this strengthens necessary mixed-rank capacity conditions.
Key63 remains OPEN. No restriction on actual original moduli is assumed.

## Matched cap schedule and adaptive correction

Use exactly external_key63_ranks/KEY63_RU.md §2 cap
 a_q=b_q(q-1)/(100(q-1)+b_q j_q), q<=65536, and 3/2 beyond.
The combined K* majorant and pure separation are as proved in
COMBINED_ADAPTIVE_CAP.md and COMBINED_ADAPTIVE_CAPACITY_K5.md. Here adaptive
cap is used only q<=251; thereafter use the ordinary constant a_q cap.
Then the source shifted-hinge identity
 Phi_a(P+z)-Phi_a(z)=(a/(b_q/100))[
 Phi_{b_q/100}(P+z+j_q/(q-1))-Phi_{b_q/100}(z+j_q/(q-1))]
allows exact original source prices. All stage caps are <=the external rank
law caps, indeed equal as fixed maxima. The pure source row matrix is fully
regenerated with the joint improvements in external joint/result.log (same
19 row masses improved via 27 exact improvements, already verified in that
source package). No row mixing: base mixed+pure+suffix bound retained per
row, and rank correction added to that same row before taking maximum.

For a particular inner x, choose any feasible projection scheme of the
selected low-rank pairs, as in KEY63_RU.md. These may depend arbitrarily
on x; after exterior nesting, the estimates are uniform over the scheme.
Let B be actual low projected stage load, P actual pure, Y all additional
unrestricted higher-rank direct loads. For fixed future baseline f, write
 K*(z,f)=Phi_a(z)+f0+a Delta−S(z,Delta),
 S=min((a-beta(z))*Delta, h(z)), 0<=S<=a−1, S nonincreasing in z.
Then the extra cost satisfies
 K*(P+B+Y,f)-K*(P+B,f)
 <= Phi_a(P+B+Y)-Phi_a(P+B) + (a−1) 1_{Y>0}.
For an ordinary fixed-cap stage the extra saving penalty is zero, because
S=0. In the exterior nested state with D positive preceding exponents,
higher ranks >=r require D>=r−1. Thus for adaptation q<=251 bound the
additional penalty by M(a_q−1)*Pr(D_prior>=r−1), using the elementary
symmetric sum of degree r−1 in preceding a_p/p, exact Fraction union bound.
The extra correction from future high ranks is propagated by the same
constant-cap expectation: if a nonnegative proposed extra G is increasing
in earlier valuation states, its contribution in each of K*'s two
nonnegative affine mixtures is <= its constant a_q mixture. Apply this
comparison AFTER the exterior raw increasing-supermodular recursion and
nested rearrangement; the penalty D-threshold is then only a positive
arithmetic upper on a canonical nested state (no attempt to align a
nonconvex indicator). Both the direct hinge increment bounds and the D
penalty are increasing in prior coordinates. The external low projected
load J upper uses only projected rank <=r−1, while K* base separately
upper bounds this by K(T−1), so no need to enlarge J in the surcharge.

## Improved direct-rank price and normalized layer threshold

For the external rank law state (D,E), its balanced support polynomial
supplies t=1+#high direct lower factors, and J=K*#low projected lower
factors (all exact same as KEY63_RU.md §3). Put p=q−1, a=a_q. The direct
hinge increment is bounded by either
  [a(P+Y)−(a−1−aJ/p)_+]_+,  or aY.
Both are valid before alignment (external equation (3) and Lipschitz).
For the first choose lambda=[a*t*h0/p−(a−1−aJ/p)_+]_+;
  integral f(P+Y) <= lambda M+integral(f(P+Y)−lambda)_+.
The latter is a nonnegative convex nondecreasing function of the same raw
load, so joint inner alignment and H(n) wheel-max substitution are lawful.
For the second use lambda=a(t−1)h0/p and the same raised linear hinge.
For a given (q,state), take the smaller VALID normalized top-M upper with
h0=17 to choose which of the two raw hinge functions to charge. Missing
state first-moment excess is a positive linear bound in H and T, so the
same normalized first moment H1 is valid. This reduces the earlier full
cap-law H first moment ~2.46689 to ~.75495. It is not nonconvex clipping.

For better row coherence, aggregate the chosen positive hinge functions
into one scalar integral profile G(H): each exact weighted affine term
(uH−r)_+ is stored at its TRUE positive integer activation index
k=floor(r/u)+1, slope rounded up and intercept down at 10^30. For integer
H>=h0, the SAME rounded ledger difference Gbar(H)−Gbar(h0) is an upper
on the true raised-hinge difference, since the per-term rounding error is
nondecreasing in H after the true activation (zero before, nonnegative
jump at threshold, then increasing). It is not subtracting unrelated
upper values. For H<=h0 the raised costs are zero. Missing inner first
moment is charged with the full upper slope sum times the external delta.

Now for each specific row and each allowed profile orientation choose h0
where the represented weighted tail crosses actual normalized mass M.
Apply raising before inner alignment to each chosen affine hinge with this
h0; aggregate represented terms and weight by that row's exact 24-bin
profile, scaled M/(192*its certified mass). Constants Gbar(h0)*M are paid
exactly once at actual mass M; missing slope charge is full global, not
scaled or deleted. This is a valid row-specific choice of separate bounds,
not assumption that actual smooth valuations are nested. The universal row
maximum is taken only after adding this row's pure base price, unbounded
suffix and early adaptive saving penalty. H_cell.log has exact cell weights
reproducing ALL aggregate multi.log histogram entries, source files unchanged.

## Exact scope/results

Use window selected low ranks 2..r−1, q<=2^29, m<=2^287 (no additional
s cutoff), as external KEY63_RU. All higher ranks directly paid; all
q>2^29 paid by external complete unbounded cubic tail 8453175642/10^15;
all large m in selected range paid by existing conservative 17660877450/10^15.
These external original caps are no smaller than ours. Every unmatched
selected low-rank active pair can be left to the end; its maximal weight
unit is exactly the external 6239160/1758267269. Therefore for full cover
integral R>=g, where g is same-row reserve before deferred pairs, and
R<=min(1,w_* D5). For integer t with t*w_*<g/M, ordinary density of
D5>=t+1 is >=(g−M t w_*)/[C(1−t w_*)], as in external theorem (2).

Exact shifted K5 baseline using adaptive early + full fixed later/tail:
 max21116827449200, reserve1658840199387, worst row8, scale10^15.
The row-coherent direct rank correction gives:
 - r7: reserve −4279258538285 (fails)
 - r8: reserve −294068028052 (fails, not a proved necessary bound)
 - r9: reserve **1027005077908**, hence **D5>=13** on ordinary density
   **1930886828/10^15** (selected ranks2..8).
 - r10: reserve **1452734213014**, hence **D5>=18** on ordinary density
   **2711733580/10^15** (selected ranks2..9).
Thus previous external K5 r10 D5>=2 is substantially strengthened on this
same type of window. The two positive guaranteed sets may differ. This
is not a global bound on weighted overcapacity R and does NOT prove no
cover. The new strict K5 full-capacity threshold was already archived.

See combined_adaptive_rank_schedule.py, combined_adaptive_rank_exact.cpp,
combined_adaptive_rank_compare.py, pure_matrix_rank_joint_recompute.py,
combined_adaptive_rank_row_surcharge.py and exact logs. Raw external rank
law functions in rank.py and source files are reused with their original
verified inputs. The previous coarse full-hist surcharge and top-M common
comparison logs are included as intermediate bounds. The rank7/8 remaining
negative comparisons are not evidence of actual feasible coverage.
