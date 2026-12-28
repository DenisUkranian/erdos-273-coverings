# Combined adaptive-cap convex majorant, exact prefix certificate

This theorem is unconditional as a finite measure inequality. Its numerical
application uses the Fast_UA row/cap certificate. The exact prefix result is
strictly stronger than its same-source constant-cap prefix but does NOT close
the six-prime problem or the full exterior tail.

## Abstract kernel inequality

Let p be a prime axis and 1<=c<p a fixed cap. In a fixed earlier fiber let z
be a nonnegative sum of weights of retained forbidden p-cylinders, hence a
union bound. Define theta=1-1/c and
  beta(z)=1/(1-z) if z<theta, c otherwise;
  Phi_c(z)=(cz-c+1)_+; h(z)=(c-1-cz)_+.
A conditional survivor kernel with cap beta(z) has own loss <=Phi_c(z) if
there are no omitted classes. More generally if the omitted p-cylinder sum
is H>=0, actual loss <=Phi_c(z)+cH, directly by Lipschitz of Phi_beta and
Phi_beta(z)=Phi_c(z). In all cases the conditional rectangle caps are <=c.
The omitted H term can therefore be charged at the original constant-cap
first moment, independent of the backward adaptive recursion. The mass may
be <1; augment the p-incidence law at the all-zero vector when evaluating a
nonnegative future cost upper, without claiming those dummy points survive.

Let f(S,e) be a single shared nonnegative increasing supermodular future
cost on earlier incidence bits S and nested p-axis incidence vector at
valuation e. The vector e>=1 includes all bits whose required exponent is
<=e, so these vectors are ordered coordinatewise. Write f0(S)=f(S,0),
Delta(S)=sum_{e>=1} nu_e (f(S,e)-f0(S)), nu_e=(p-1)/p^(e+1).
For a finite retained exponent depth E, collapse the entire e>=E probability
into e=E (nu_E=p^-E). In either case sum nu_e=1/p.
By exact positive supermodular uncrossing, conditional marginal caps
beta(z)/p^a dominate actual future cost by f0+beta(z)*Delta. The same holds
for all actual phases, not assuming nested placement.

Instead of separately majorizing beta(z), combine both terms:
  K*(z,S)=Phi_c(z)+f0(S)+max(beta(z) Delta(S), c Delta(S)-h(z)).
Clearly this dominates own retained loss + actual expected future, and is
pointwise <=Phi_c(z)+f0+c Delta (the constant-cap backward bound). Equality
with the unmodified adaptive bound holds when Delta<=1-z or z>=theta.
The constant cap is never exceeded by this new combined majorant.

## Proof of joint supermodularity (all branches)

Write d=Delta>=0. For z<=theta, Phi=0. The first branch wins precisely
when d<=1-z (except the common endpoint). It equals f0+d/(1-z); the other
is f0+c d-(c-1-cz). For fixed d the slope of the first is d/(1-z)^2,
nonnegative and increasing. If there is a switch in (0,theta), it is at
z=1-d, where left slope=1/d<=c (since d>=1/c for such a switch). The
second-branch slope is c. For z>=theta the entire expression has slope c.
If the first branch persists to theta, its left slope d*c^2<=c. Thus the
complete function is increasing and convex in z, globally, even at z>1.
There is no nonconvex capping after uncrossing.

For fixed z the d-dependent part psi_z(d)=max(beta(z)*d,c*d-h(z)) is
convex, increasing, and c-Lipschitz. For arbitrary earlier S,T, write
I=S intersection T, U=S union T, delta F=F(U)+F(I)-F(S)-F(T).
By the common raw future supermodularity, each f_e-f0 is increasing in S
(nested added p-bits have increasing differences), so Delta is increasing.
Moreover delta Delta>=-delta f0/p, because all delta f_e>=0 and
sum nu_e=1/p. For any monotone d on this lattice and convex increasing
Lipschitz psi with constant c, delta psi(d)>=c min(delta d,0): when
 delta d>=0, the extreme pair d(I),d(U) majorizes the middle pair; when
 delta d<0 increase d(U) by -delta d to restore that inequality, costing at
most c(-delta d). It follows delta(f0+psi_z(Delta))>=0 using c<=p.
So K* at fixed z is increasing supermodular in the earlier incidence bits.

Increasing differences in z and S: it suffices to consider d increasing.
For each z<theta, the z-slope is d/(1-z)^2 when d<1-z, and c thereafter.
At that d threshold the slope jumps upward, since 1/(1-z)<=c. For z>theta
the slope is constant c. Hence K*(b,S)-K*(a,S) increasing in S whenever
b>=a. Integrate the one-sided slopes, or apply the explicit linear/rational
branches separately across the breakpoints. Finally if z(S) is nonnegative
increasing supermodular, K*(z(S),S) is increasing supermodular: start at
z(I), use fixed-z supermodularity there, then add increments of lengths
z(S)-z(I) and z(T)-z(I) to U using increasing differences and convexity.
The available increment z(U)-z(I) is at least their sum. This proves the
composition for arbitrary shared incidence geometry, including each z a
positive sum of products of lower-axis indicator bits.

Apply the statement backward through any finite ordered sequence of axes.
The terminal cost is zero (or any nonnegative increasing supermodular
upper for the later tail). All retained costs are now one increasing
supermodular function of the remaining earlier bits, eligible for the
common inner-row alignment. Exact adaptive survivor mass uses the true
filtered conditional subprobability; the recursion evaluates its upper
loss against normalized base row mass, not a spurious superprobability law.

## Prefix arithmetic

Run combined_adaptive_prefix.cpp with include path fast_latest and 1-2
threads, arguments `2 43`. It processes q=43,41,37,31 backwards, exact
integer-scaled source gates for each earlier exterior shift. Prior exponent
0,1,>=2 is retained (only labels having prior exponent<=2). The future
kernel weight sum at these levels is [(1-beta/p), beta(p-1)/p^2, beta/p^2].
For f1>=f0,f2>=f1 its Delta numerator is (p-1)(f1-f0)+(f2-f0), denominator
p^2. Both branches computed with exact integers and upward rounding; their
constant-cap and adaptive values compared for all represented grid states.
Using upward f0,f1,f2 is safe because both branches are nonnegative affine
mixtures of them plus an exact constant, and z is increased monotonically.
A stage's retained load uses literal Fermat necessary tests for small
lower factors, conservative small-wheel and geometric power tail for large
ones. All exponents of the current q are included. This is the same gate
source as the previously archived superkernel pilot.

The inner n<=10^12 cap-law grid has 1,469,549 states and exact downward
weights. Aggregate each final kernel over 24 coarse cells; row i price uses
min orientation with its exact certified row weights and normalization to
M. Missing first moment is charged explicitly. Let B1 be complete inner
cap-law first moment and B1_grid its downward represented part. For q let
A_full=prod_{31<=p<q}(1+c_p/(p-1)),
A_trim=prod_{31<=p<q}(1+c_p/p+c_p/p^2).
The additional upper for all omitted prior powers and unrepresented inner
valuation states is exactly bounded by
 c_q/(q-1) [B1(A_full-A_trim)+A_trim(B1-B1_grid)].
The first term pays omitted earlier labels on the entire measure; the second
pays the retained kernel outside the inner grid, which is <=its constant-cap
linear first moment by the theorem. They are disjoint. Retention of exponent2
is only a computational separation, not a bound on admissible moduli.

Exact all80 row comparator (density scale10^15):
 fixed maximum 13086497835520, adaptive maximum 12965592699477,
 both worst row72, reduction 120905136043; every row reduction >=71313368976.
Remaining available prefix mass 9810074949110; later q are not yet excluded.
Exact symbolic branch stress and shared raw lattice check: 34446 rational
branch/increasing-difference checks, 128000 lattice comparisons, all pass.
The analytic proof above (not a finite test) justifies arbitrary incidence.

A coarse scalar all-q pilot replacing all lower gates by H(n)*T/(q-1) has
huge top-M expense 1.29749 adaptive vs1.32207 fixed. It is explicitly a
floating diagnostic, not a certificate, and cannot close six. The new
majorant is promising for improved conditional multiplicity K and pure
increment separation, not for that raw coarse replacement.
