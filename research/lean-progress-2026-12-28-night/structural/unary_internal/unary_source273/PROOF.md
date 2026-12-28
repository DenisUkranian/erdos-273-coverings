# Actual unary source payment and adaptive high-component debit

**Partial necessary conditions for Erdős Problem 273, using the inherited
Fast80 inner-measure receipts. The unrestricted covering problem remains
open.** No upper bound on original multiplicity, exponents, or rank is
used in the theorems. The numerical estimates are exact rational/integer
arithmetic with explicitly paid omissions. The inherited inner measure
and upstream generic support-price tables are not newly rebuilt or
kernel-checked in this archive.

## 1. Definitions and one common actual measure

Fix the actual finite legal original family and the CRT split at 29.
At a genuine inner survivor x, retain each actual outer pure-real
domain A_p in its ambient prime-power coordinate of cardinality Q_p.
Let P_p(x) be the sum of the ambient gate fractions of all original
active pure labels on p; it upper bounds the fraction outside A_p.
Let T_p(x) be the ambient measure of the union of all actual live
mixed p-gates restricted to A_p. In computing this set union, duplicate
original labels need not be counted and gates of rectangles dead on
some real domain can be omitted. In particular T_p<=1, with no
assumption on the number of labels giving the union.

Use the raw outer cap a_p from Fast multi.log (the cap numerator
divided by 100), then 1.6 beyond 1531, and 1.5 beyond 65536. These
are the SAME caps as the supplied rowwise pure receipt and generic
support excess certificate. Write Phi_a(P)=max(0,1-a(1-P)).
The common actual inner submeasure mu, on genuine survivors, has
mass M=22775667648587/10^15 and ambient density at most
C=256547291/8294400. Its 80 profile rows retain their actual phase
coefficients across all prices; the inherited receipt supplies
upper integrals of Phi_ap(P_p), not independent pointwise maxima.
The supplied data come from the Fast package and its improved
row mass proof. All current prices use the original caps, not
the later shifted cap schedule.

## 2. Capped pivot subprobability — no assumed beta

For a chosen set H of pivots, allocate the actual real subprobability
omega_h on A_h by constant density relative to the ambient uniform
axis until its total mass is

    g_h = min(1, a_h |A_h|/Q_h).

Thus each real atom has weight at most a_h/Q_h, including if A_h is
tiny or empty. If omega_H is their independent product, its missing
mass satisfies

    1 - G <= sum_{h in H} Phi_ah(P_h),   G=prod g_h.

An empty pivot contributes the full pure price; there is no
normalization by g_h and no fictitious real atom. If a hypothetical
cover were present, each genuine pivot assignment either hits an
internal event, or the residual covering has charge at least two
under the checked critical-axis criterion. Thus

    1 <= 1-G + integral [internal hit indicator + half residual charge]
              d omega_H.                                      (A)

The first residual indicator on p not in H (pure plus unary
exclusions cover its axis) is bounded by the ordinary increasing
hinge Phi_a(P+B), where B is the ambient measure of the union of the
residual unary gates. The other residual indicator (pure-empty or
nonempty critical) implies P+T>=1. If T<=s<1/a, it is bounded by
Phi_a(P)/(1-a s). This is simply the implication
P>=1-s => Phi>=1-a s. If no pure-real point exists on a nonpivot,
both indicators are automatically one and the same prices cover it.

The unary union B is at most the sum of the fractions p^-j of those
original mixed labels whose outside-H support is exactly {p}, and
which are active at the actual pivot assignment. Thus all such
moduli are

    m=2 d p^j prod_{h in H} h^b_h,  j>=1, at least one b_h>=1,

where d is smooth on primes up to 29 and m+1 is prime. Distinct
original labels guarantee that each m is counted at most once in
this sum. No arbitrary numerical beta or small partner-load
condition is presumed.

For comparison, an additive alternative to the direct hinge is

    I[P+B>=1] <= Phi_a(P) + a B I[P>=1-T].

The extra charge is zero outside the relevant near-pure region.
For T<=s one may majorize B I[P>=1-T] by B P^j/(1-s)^j for
j=0,1,2, or use the cap Phi(P)*a s/(1-a s). Capped omega_H gives
the exact union Fubini bound on B and its products. Every nonnegative
monomial in the original active inner indicators is bounded by
their joint class rectangle cap at the LCM of the corresponding 2d.
That is exactly the divisor moment in the model n with weights
w(n) used in Fast. No independence of different original labels
is assumed. mixed_moment.cpp and budget.py implement these
same-source bounds. Their best singleton result is weaker than the
direct method below and is retained for comparison.

### Convex pivot alignment for the first indicator

Use the actual capped omega_H product, and condition on a fixed
inner x. Convex positive-part alignment on each pivot coordinate
dominates its many class indicators by nested initial intervals
with probabilities

    Pr(E_h>=b)=a_h/h^b, b>=1.

These auxiliary exponent variables are independent in the upper
model: we start with the independent product omega_H, align each
coordinate successively, and append missing mass with no pivot
indicators. Adding the nonnegative pure hinge on the appended
mass is safe. Each inner point uses the SAME full law, independent
of which pure atoms survived; we never model actual events as
independent. This is the standard one-axis convex alignment
under a rectangle density cap, as in Fast Base_UA.md and
Rectangle.md. The resulting pure source at p, for a fixed
outer state e=(e_h), is bounded by all labels with
v | prod_h h^e_h:

    S_p(n,e)=sum_{d|n} sum_{v|prod h^e_h}
                   sum_{j>=1, 2 d v p^j+1 prime} p^-j.

The v=1 term is the pure source. The pure inner class residue
alignment is precisely the ordinary positive-part alignment of
the Fast inner source, applied to one nonnegative label sum with
coefficients fixed once e is given. Hence its 80 valid phase
profile coefficients also apply to this hinge. In the branch
e=0, every v>1 disappears, so one may use the original exact
rowwise pure hinge receipt directly. The other branches use
the matching same-row cap/profile on the source S_p(n,e).
Nothing is transferred between different inner rows.

Use exact finite exponents e_h=0,1,2, with probabilities

    Pr(E_h=0)=1-a_h/h,
    Pr(E_h=b)=a_h(h-1)/h^(b+1), b=1,2.

For omitted exponent patterns, use the *full* nonnegative linear
upper bound a_p tau(n) prod(1+E_h)/(p-1). Its moment is exactly
paid: product of full moments (1+a_h/(h-1)) minus the sum of all
retained pattern moments. All larger exponents and powers are
therefore included. There is no assertion that the terminal
indicators themselves can be convex-aligned.

### Exact finite source calculation

hinge.cpp uses all 399341 smooth n<=10^10 states and all
2034066 divisor edges. It tests prime successors by necessary
primality screens; possible false positives only increase the
price. For small cofactor n*v it uses the inherited exact
power-source upper routine. For others the first power is
screened and *all higher powers* are paid by the convergent
geometric remainder. Each coefficient and weighted sum is
rounded upward; model state weights are rounded downward as
in Fast. The missing first moment is exactly
B1-known, with B1 = 994601930807443/242165691187200.
It multiplies a_p (1+e_31)(1+e_37)/(p-1). The code outputs
24 phase bins for each q=37..251 and retained pivot pattern.

The independent exact composition uses the six profile vectors
from paired.json for each candidate inner row, takes their
minimum on the SAME hinge, and scales from its actual lower
mass to M using the improved mass list in Fast's checked log.
Missing moment error is left unscaled (a safe enlargement).
For q>251 use both residual indicators bounded by the
unchanged Phi/(1-a k/q); the inherited infinite pure tail
uses a<=1.5 and q>=65537. The per-row sum is formed first,
then the maximum over the 80 rows is taken.

For fixed H={31} there is no internal mixed event at all, so
(A) needs no internal debit. Assuming only T_p<=k/p for
every nonpivot coordinate p, the following exact margins
hold WITHOUT any beta hypothesis on conditional unary
fractions, any normalization threshold, or any multiplicity
restriction:

| k | strict reserve numerator, scale 10^15 |
| ---: | ---: |
| 5 | 2584100335784 |
| 6 | 1923949089777 |
| 7 | 1194989032637 |
| 8 | 379650867825 |
| 9 | -545729760251 |
| 10 | -1655130612743 |

The negative entries are insufficient bounds, not impossibility
of the assumed regime. For H={31,37}, k=9 has reserve
468134838037 before the genuine internal event debit, which
has NOT been uniformly bounded below that reserve.

Consequently a full covering (without assuming the low-axis
condition everywhere) MUST have on mu-mass at least
379650867825/10^15 a nonpivot p!=31 with T_p>8/p.
The ordinary inner density is at least 12274447123/10^15.
Proof: restrict the actual mu to the good points with
T_p<=8/p for all such p. At those points (A) and the necessary
residual charge make the upper score at least 1 under a cover.
All prices are nonnegative and the same full-mu upper receipt
bounds the restricted integral. Thus the good mass is at most
M minus the reserve. This argument does not assert that the
good condition holds on every legal family.

## 3. Explicit unconditional unary-return summability

For any *fixed finite* pivot block H, even without the pure
threshold condition, the newly unary original labels have m=d' p^j,
where every prime divisor of d' is in the fixed set D0 of
inner and pivot primes, including 2, and p is prime outside D0.
Let C_D0 be the following upper constant:

    C_D0 = prod_{ell in D0} (1-1/ell)^(-2)
           prod_{ell outside D0} (1+sum_{b>=2}(b+1)/ell^b).

It is finite; one may enlarge D0 to include all primes through
37 when H={31} or {31,37}. In that case, for ell>=41 the
last sum is <=4/ell^2, and the omitted-prime product is at most
exp(4/40)<=10/9. Thus an explicit rational upper constant is

    C_D0 <= 10319775578685444001 / 205426954327818240 < 51.

The tail j=1 uses an elementary uniform two-linear-form
upper-bound sieve, proved here for completeness.

For integers n in an interval of length X with n>=X, sieve
n(d'n+1) by primes ell outside D0, ell<=z<=X. There are exactly
two roots modulo each such ell. Set g(r)=2^omega(r)/r on
squarefree r coprime D0, and h(r)=prod_{ell|r}(ell-2)/2.
Write G(z)=sum_{r<=z}1/h(r) over those r. Choose squarefree
weights lambda_d supported d<=z with lambda_1=1, by specifying
y_r=mu_Mobius(r)/(h(r) G(z)) and inverting

    lambda_d g(d)=sum_{d|r<=z} mu_Mobius(r/d) y_r.

The inversion gives sum_{d:r|d}lambda_d g(d)=y_r and
lambda_1=sum_r mu_Mobius(r)y_r=1. For sifted n the weight
sum_{d|n(d'n+1)} lambda_d is 1. Counting residues modulo
[l,d] has main X g([l,d]) and absolute error at most the
number of roots 2^omega([l,d]). Expand
g([l,d])=g(l)g(d)/g(gcd(l,d)); the factor 1/g(gcd)
is sum_{r|gcd}h(r). The quadratic main term is then
sum_r h(r)y_r^2=1/G(z). Moreover

    |lambda_d| <= 1/g(d) = d / 2^omega(d),

so the total error is at most
(sum_{d<=z}d)^2 <= (z(z+1)/2)^2.
When n and d'n+1 are both prime and n>z, they pass the sieve.

For a lower bound on G(z), decompose each integer n<=z as r*s,
where r is the product of the primes outside D0 occurring
in n to exponent exactly 1. Then r is squarefree coprime D0
and coprime s, and tau(n)/n=2^omega(r)/r * tau(s)/s.
The allowed s have arbitrary exponents on D0 and either
zero or at least two on the other primes, so their full
reciprocal-divisor sum is C_D0. Since 1/h(r)>=2^omega(r)/r,

    sum_{n<=z} tau(n)/n <= G(z) C_D0.

The left is >=(sum_{a<=sqrt(z)}1/a)^2 >= log^2(z)/4.
Consequently the sifted count is at most
4 C_D0 X/log^2(z)+(z(z+1)/2)^2.

Take X=2^j, z=2^floor(j/5). Use log 2>2/3 and
(z(z+1)/2)^2<=z^4. The dyadic reciprocal sum over primes
p with d'p+1 prime is bounded by

    9 C_D0/floor(j/5)^2 + 2^(4 floor(j/5)-j).

For any integer t0>=2, summing over j>=5t0 gives
45 C_D0/(t0-1)+4*2^(-t0). For all p>=2^(5t0)
and higher powers j>=2, summing over every integer p
instead of primes gives
sum_{p>=X} 1/(p(p-1))=1/(X-1).

By the ordinary inner rectangle caps, summing all possible
smooth cofactor activations contributes <=B1. Summing all
nonempty pivot supports and powers contributes exactly

    R_H = prod_{h in H}(1+a_h/(h-1))-1.

The entire actual integrated unary tail for p>=2^(5t0)
under the capped pivot product is therefore bounded by

    B1 R_H [45 C_D0/(t0-1)+4*2^(-t0)+1/(2^(5t0)-1)].

This bounds the true integrated unary **set union** from above
(by its original distinct-label sum) for arbitrary original
multiplicity, without assumed prime density. It is a provable
uniform summable tail for the fixed H, but its constants are
very coarse: for H31 the leading numerator is about 656.11,
so it is not the useful small-cutoff estimate. The much sharper
direct hinge proof in Section 2 pays the relevant price rather
than needing this raw first moment.

## 4. Adaptive all-high block, actual internal failure versus survival

Fix k and put H(x)={outer p: T_p(x)>k/p}. The set may vary
arbitrarily with the actual inner point. Every nonpivot p
then has T_p<=k/p. For this deterministic comparison there
is no cap requirement on the pivot assignment: if the internal
system on H has an actual pure-real assignment avoiding all
mixed events supported wholly in H, fix such an assignment.
All remaining mixed events either die, become unary, or have
rank at least two. The critical-charge argument yields an
ordinary real survivor whenever the nonpivot score
sum_{p outside H} Phi_ap(P_p)/(1-a_p k/p)<1.
It is important here that the nonpivot estimates use only the
deterministic full union T bound, not a conditional probability
or a prescribed density cap on H.

Otherwise the internal system covers the entire pure-real
product on H. Define, for each support S subset H of size>=2,

    V_S(x)=sum_{active original labels e with support S}
                       prod_{p in S} a_p/p^v_p(u_e),

and V_H=sum_{S subset H}V_S. This upper cap weight is
valid regardless of overlaps, including duplicated
projections; using actual rectangle unions would only reduce
it. Multiplying the ambient internal union inequality by
the cap product gives

    V_H >= prod_{p in H} a_p |A_p|/Q_p
        >= prod_{p in H} g_p
        >= 1-sum_{p in H} Phi_ap(P_p).

This includes a pure-empty pivot, where the product is zero
and the pure charge already reaches one. For any gamma>=1 and
h=1-1/gamma, it follows on internal-impossible points that

    1 <= gamma sum_{p in H} Phi_ap(P_p) + gamma(V_H-h)_+.

Thus for a full cover the following necessary score is >=1
at every actual survivor, whether internal survival or
internal failure occurred:

    sum_p max(gamma, 1/(1-a_p k/p)) Phi_ap(P_p)
       + gamma (V_H - h)_+ .                            (B)

Only p not in H needs a_p k/p<1; for the displayed common
upper we choose k small enough that all denominators are
positive. The deterministic dichotomy avoids imposing a
uniform capped conditional law on a variable pivot set.

If the internal support set has at most n members, assign
each member threshold t with n*t<=h. Then

    (V_H-h)_+ <= sum_S (V_S-t)_+.

More generally with n_2 pair supports, n_3 higher-rank
supports, choose t_2,t_3 so n_2 t_2+n_3 t_3<=h; use the
two corresponding excess sums. The sums on the right may
be enlarged to the entire original family, with arbitrary
multiplicity and no restriction on outer prime count.
This is a set/group inequality on one actual inner point.
If the internal system decomposes into independent support
components, only one component needs to be taken on the
internal-failure branch: otherwise choose surviving assignments
component by component. Thus unrelated isolated high axes
do not force paying more internal supports.

The inherited Fast orders.log gives generic support excess
integrals for t=.07,.08,...,.13, independent of M (absolute
full original rectangle upper). The higher-rank excess may
use a separate threshold. Its generic computation uses the
same smooth cap model: for S fixed,

    integral (V_S-t)_+ <= sum_n w(n)(b_S H(n)-t)_+,
    b_S=prod_{p in S} a_p/(p-1).

Here H(n) is the maximum count of eligible 3,5,7-wheel smooth
divisors given by multi.log; all omitted smoother states
are bounded by the missing second divisor moment. Indeed
(z-t)_+<=z^2/(4t) for z>=0. The sum of b_S^2 over all supports
of rank>=3 is bounded by the third elementary symmetric
moment divided by 1-A/4, where A=sum_p (a_p/(p-1))^2; all
primes above65536 are included using the exact upper
9/(4*65535). Only finite support products b_S with
b_S max(H)>t occur in the retained histogram; the script
enumerates ALL such supports, including higher ranks beyond
three. For t>=.005 the retained terms with a prime >65536
and rank>=3 vanish by the checked elementary upper bound.
All remaining tails are paid by the second moment expression.
The rank-specific new excess is therefore rigorous and does
not need an arbitrary finite rank return.

### Exact density consequences

Use the fixed 80 rows as above. Under a complete covering,
on each point where the specified small-H or few-support
configuration occurs the same valid score upper is necessary >=1.
Its common integral bound is below M by the stated reserve,
so the complement has mu-mass at least the reserve and
ordinary density at least floor(reserve/C). The resulting
statements are all for the ORIGINAL legal family. Different
rows in the following table need not hold on the same
subset unless expressly stated.

1. Adaptively pivot all exceptional high axes if their number
   is at most one. There is no internal support or internal
   excess debit. k=5 gives reserve 209060757738 and density
   6759118532 in units 10^-15. Hence two distinct axes T_p>5/p
   are necessary on a set of positive ordinary inner density.

2. If H has at most two axes, there is at most ONE internal
   pair support. k=4, gamma=100/87, t=.13 gives pure debit
   21235575145605 and excess debit 852935254442.
   Reserve 687157248540, ordinary density 22216399401 in
   units 10^-15: at least THREE distinct axes T_p>4/p.
   Even without an axis-count restriction, the same proof
   shows at least TWO distinct internal mixed supports wholly
   within H on that density. k=5 with this numerical method
   is still negative.

3. With k=3, if H has at most TWO actual internal supports
   (of any ranks), gamma=50/41 and t=.09 per support gives
   pure debit20641835623693 and excess1683166715280,
   reserve450665309614, density14570406608. Thus at least
   THREE distinct internal mixed supports entirely among
   simultaneously high axes T_p>3/p are necessary on this
   density. If H has fewer than seven axes all these supports
   have rank2--6; otherwise seven high axes already exist.
   This is a same-point disjunction, not an intersection
   with independently obtained earlier external rank regions.

4. A genuine SAME-POINT stronger region follows by one common
   pointwise envelope, gamma=100/83, t_2=.13, t_3=.04.
   If |H_4|<=2 there is at most one internal pair support;
   if H_3 has at most two internal supports and at most one
   pair support, the sum of their thresholds is <=.17
   (this also covers two higher-rank supports). For either
   failure condition, use the larger pure coefficient with
   k=4 and the SAME excess upper
   gamma*(E_all(.13)+E_rank>=3(.04)).
   Values are 742053671364 and 94574419804 respectively.
   Strict reserve307221343921, ordinary density9932736787
   in units 10^-15. Therefore on these SAME inner points
   a hypothetical cover must satisfy BOTH:
   - |H_4|>=3, and
   - H_3 contains >=3 internal supports OR >=2 distinct
     internal binary-support groups.

   The alternative of exactly two binary supports prevents
   claiming the stronger intersection with >=3 supports.

5. A sharper triple-source refinement gives a further
   topology restriction for k=2. The exact set of 350
   largest-cap triple supports is listed in triple_jobs.txt.
   For each, screen the first-first-first shifted prime
   source using necessary primality, and pay all remaining
   powers by the geometric sum. Use the same 399341 inner
   states, 24 phase profiles, matching row masses, and
   missing first moment. Replace the corresponding retained
   generic hinge term by the smaller of it and this new
   full rowwise upper; keep the full old missing-second-
   moment charge as an additional harmless overpayment.
   At threshold .015 the worst row higher-rank excess
   becomes277802279415, rather than607986997575.
   If H contains at most TWO pair supports and at most ONE
   higher-rank support, choose gamma=200/169, thresholds
   .07 for each pair and .015 for the higher support. The
   exact reserve is67312643555, ordinary density2176277085.
   In particular on these points either H has >=4 axes,
   or H has exactly three axes and every one of the THREE
   binary pair supports among them is present. This rules
   out the three-axis path or sparser topology in this
   positive-density region. It does NOT rule out the triangle.

All original moduli, arbitrary prime powers, and support ranks
are allowed in these statements. The intermediate support
excess bounds are cap upper weights, not exact cover densities.
Every density inference refers to a strict reserve on one
common actual mu. A universal result excluding all remaining
high-axis/internal-support configurations is still missing.

## 5. Included exact replay material

The archive includes the source and logs for the positive
unary-source and high-block statements, the full previous
receipts used, the inherited primality source upper routine,
and the independent mathematical derivation in this note.
The finite source arithmetic uses unsigned 128-bit intermediates
and explicit assertions, and its Python composition uses
fractions and outward integer rounding. The OpenMP triple
log may be sorted before comparison on replay. The cap tables,
phase coefficients, and improved row masses are inherited
from the prior verified Fast package. The full original
Fast proof is not reproduced in this small archive.

The direct unary payment is strong enough to remove the
beta hypothesis through k8 for the singleton pivot; the
adaptive high-block proof is strong enough to force three
high axes and multiple internal supports. Neither supplies
the unrestricted final upper bound on arbitrary mixed
families. No claim of full solution is made.

### Refined common region

The same common-region argument of item 4 can use the refined
triple source at threshold .03 instead of the generic higher-rank
price. With gamma=25/21, pair threshold .13 and higher-rank
threshold .03, the common score uses pair excess upper742053671364
and the refined higher-rank excess worst-row upper122546054887.
The reserve improves to353158619593 and ordinary density to
11417929392, in units 10^-15. It certifies the same simultaneous
properties, still with the alternative of two internal binary
supports rather than claiming three supports in all cases.
