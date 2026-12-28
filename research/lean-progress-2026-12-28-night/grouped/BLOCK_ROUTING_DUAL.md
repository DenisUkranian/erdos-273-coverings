# Exact block routing: atom union costs, fractional dual, and k/2 rounding

This is a conditional local theorem, not a closure of key 63. It applies to arbitrary finite CRT products, arbitrary repeated rectangles and any partition into blocks. It neither assumes a common four-axis quantitative survivor theorem beyond the verified `external_key63_ranks/FOUR_RU.md` nor treats a pointwise aligned upper envelope as an actual marginal measure.

## Routing definition

Let B=1,...,k (k>=2) be blocks of finite coordinate domains, and let A_B be each block's already surviving domain. A mixed event e restricts a Cartesian product of nonempty fragments F_{eB}⊆A_B on a set I_e of blocks. If removal sets D_B⊆A_B are chosen, the remaining product avoids e iff F_{eB}⊆D_B for at least one B∈I_e: otherwise choose an uncovered point in every fragment. Thus choosing a whole projected fragment is exactly equivalent to covering every forbidden point by deletions confined to individual blocks. This remains true for an arbitrary family of events; unions of repeated projections are counted once.

Assume each atom x∈A_B carries a nonnegative cost c_B(x). Normalized cost can be chosen to account for a certified local deletion margin. If total normalized deletion cost is below one, every block individually stays within its margin, so local survival yields a surviving global tuple. This implication presupposes a valid local margin theorem for each modified block; it does not derive margins from the four-axis source alone.

## Fractional relaxation

Minimize C=Σ_{B,x} c_B(x) u_B(x), with u_B(x)≥0 and z_{eB}≥0 for B∈I_e, subject to

    Σ_{B∈I_e} z_{eB} ≥ 1,
    u_B(x) ≥ z_{eB}   (x∈F_{eB}).

All u,z can be clipped at one without invalidating constraints. This LP counts every fractional atom only once. A feasible integral choice solves the exact routing problem.

The finite LP dual maximizes Σ_e y_e with y_e≥0, and nonnegative t_{eB,x} for x∈F_{eB}, subject to

    Σ_{x∈F_{eB}} t_{eB,x} ≥ y_e   (e,B∈I_e),
    Σ_{e: B∈I_e, x∈F_{eB}} t_{eB,x} ≤ c_B(x).

Weak duality is immediate by multiplying the primal inequalities; for optimal equality use finite LP strong duality. Each block's t distribution can be capped to have total exactly y_e for each incident event. It exists iff for every subset J of events incident to B,

    Σ_{e∈J} y_e ≤ Σ_{x∈∪_{e∈J}F_{eB}} c_B(x).

This is the capacitated bipartite transport cut criterion (source-to-event capacity y_e, event-to-fragment atom edges unlimited, atom-to-sink cost capacity). Thus literal phase overlap is represented by true union cost rather than products of marginal event bounds. If all mixed events meet at least r blocks, summing the full-set constraints gives OPT ≤ (Σ_B c_B(∪_e F_{eB}))/r.

## k/2 exact threshold rounding

Construct random nonnegative thresholds t_B with sum exactly one, each marginal uniform on [0,2/k]. For even k use complementary pairs (U,1-U), U uniform[0,1], scale all by 2/k. For odd k≥3 use one triple (V,V+1/2,1−2V), V uniform[0,1/2], with uniformly random permutation of its three entries; the sum is 3/2, and each marginal is uniform[0,1] because the densities 2 on [0,1/2], 2 on [1/2,1], and 1 on [0,1] average to 1. Pair all remaining entries as above and scale by 2/k. All thresholds are strictly positive almost surely.

Delete D_B={x:u_B(x)≥t_B}. For any event, if every participating z_{eB}<t_B then their sum is strictly less than Σ_all t_B=1, a contradiction. Hence some fragment is fully deleted. The expected weighted atom cost is

    E cost(D) = Σ c_B(x) min(1, k u_B(x)/2) ≤ k C/2.

Some deterministic threshold choice achieves this bound (finite-valued costs, or strict feasibility by averaging). Therefore C<2/k suffices for total normalized deletion cost <1, a positive local survivor. For k=2 the relaxation is exact since the rounding factor is one and the integral optimum is at least the fractional optimum. This is equivalent to weighted bipartite vertex cover on the actual atoms, with a more compact event/fragment incidence representation. For k>2 the factor is not claimed optimal. All statements hold also for repeated projected rectangles or arbitrary exponents; no independence of phases is assumed.

For rank≥r support across k blocks, combining the dual bound and rounding yields sufficient normalized union cost <2r/k. For rank2 and many blocks this estimate may be weak; no uniform key63 source bound has been established. A raw event-weight sum cannot in general upper bound routing by the product weight: one rectangle of equal projection masses ε has product weight ε² while every route costs at least ε.

## Source scope

The verified old FOUR_RU has simultaneous local pair+unary survival on <=4 axes and a conditional rank3/4 return margin. It does not automatically give the reported latest arbitrary-rank source. A possible implementation routes higher-rank cross events into pair fragments, whose existing pair-hinge budget is free below h=.07. Cross-block rank2 events must be routed to unary fragments, and these are the unresolved cost. The source same-row reserve is small; no positive global numerical margin is claimed here.

## Extensions: sparse cross-block support and exact budgets

The rounding factor can be reduced to min(k/2,r_max), where r_max is the maximum number of participating blocks in an event: the constant threshold 1/r_max on every block always covers a whole fragment and charges at most r_max C. More generally, if a coloring with χ≥2 colors has at most one block of every color in each event (a strong coloring of its block support hypergraph), assign the same threshold to all blocks of a color. Use the preceding construction on χ colors; each event's sum of relevant thresholds is ≤1 and the cost factor is χ/2. Pair-only cross supports can use any proper graph coloring; bipartite cross support has exact factor one no matter how many physical blocks.

The expected-cost proof only applies to linear atom costs. For an actual convex block penalty, do not exchange the convex penalty and expectation in the wrong direction. In bipartite cross support, the common threshold t provides a deterministic one-dimensional sweep: left deletion sets decrease as t increases; right deletion sets increase. Any valid local budget whose cost is monotone in deleted atoms therefore defines a half-interval. Intersect the intervals from all blocks to test exact feasibility for the given fractional solution. In finite domains all changes occur at u_B(x) or 1−u_B(x); direct literal union and hinge computations at those breakpoints preserve any free surplus without a Lipschitz linearization. This does not imply that linear relaxation feasibility with arbitrary convex budgets forces a common threshold.
