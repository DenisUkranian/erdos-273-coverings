# EP273 — direct quantitative density bound with one-axis and mixed labels

This extends the product argument in TWOAXES.md of
EP273_Rectangle_20261227.zip and the uniform smooth-sieve cubic moment
in EP273_Screened_Cubic_20261227.zip. It does not use or eliminate any
historical profile rows. The original unrestricted Erdős problem is
NOT solved.

## The new theorems

Let every class have a distinct modulus m=p-1, p>=5 prime.
Call a modulus smooth if all its prime divisors are <=7, one-axis
if it has exactly one distinct prime divisor >7, and mixed if it
has at least two distinct prime divisors >7.

1. For ANY finite family with largest prime divisor <=2^29
   and NO mixed moduli, its uncovered ordinary density satisfies

       U > 3/11500000000 = 2.608695652173913... * 10^-10.

   There is no restriction on the sizes of moduli or their exponents.
   This exceeds the prior sufficient-test target 188108/10^15.

2. The same finite prime cutoff, even with mixed moduli, gives

       U > 17/85100000000 = 1.997649823736780... * 10^-10

   whenever the total mixed price
       L = sum_{m mixed} (5/2)^omega_{>7}(m)/m
   is at most 1/500. This is an unconditional implication for any
   family meeting the price condition, not a claim that every
   admissible family satisfies the price condition.

3. Without ANY upper bound on the sizes, number of distinct primes,
   exponents or number of moduli, every actual covering must satisfy

       L > 0.036.

   In particular a full cover cannot consist of smooth and one-axis
   moduli alone, even with an unrestricted number of extra primes.
   This goes beyond the previous one- and two-extra-prime results.
   It is a necessary condition, not an exclusion of all mixed
   configurations.

## Step 1: early singleton axes and late bad states

Let x be a point of the CRT coordinates for primes <=7, with
uniform measure. Restrict to those x missed by all smooth classes.
Their mass is at least 481/5000 by the existing density proof.
For each q>7 let alpha_q(x) be the fraction of the q-coordinate
covered by singleton labels 2d q^j whose smooth condition matches
x. Write X_q(x) for their sum of projected densities q^-j, so
alpha_q(x)<=min(1,X_q(x)).

For each q<=511 give the remaining allowed values of this q
coordinate total mass min(1,c_q(1-alpha_q(x))), spread uniformly.
Here c_q are the rational caps in caps.tsv. Conditional density
is at most c_q and independent across axes for fixed x, since these
labels depend on only one rough coordinate. The product measure
has total weight w(x) in [0,1] over smooth holes. The loss is
bounded by sum_q (c_q X_q-(c_q-1))_+ averaged over smooth x.
The exact aligned formula in TwoAxes.py gives the sum

    B <= 7467636051 /125000000000 = 0.059741088408,
    D = product_{11<=q<=511} c_q < 2300.

All 93 caps are between 1 and 5/2. Each calculation uses the
nonnegative deductions in the earlier two-axis proof: a label may
be rejected only by a proper divisor or base-two Fermat failure.
No primality oracle or list of missed composites is needed.
The formula is valid for any finite number of labels, because
untested powers and large smooth cofactors are charged in the
geometric reciprocal pool.

For q>511 discard smooth points with ANY alpha_q>3/5.
By convex alignment on the smooth coordinates and the screened
third moment, E alpha_q^3 <= 333/(q-1)^3. In detail, after stripping
the mandatory 2, the smooth divisor-count cubic moment is
1496495/1536, multiplied by the independently certified sieve
ratio <3411/10000. The product is <333. The quadratic moment is
bounded by 105/4/(q-1)^2 without any sieve.

The exact prime sieve through Q=2^29 calculates upward sums

    sum_{511<q<=Q} 1/q             <= 1.161619495410201423
    sum_{511<q<=Q} 1/(q-1)^2       <= 0.000265958738006853
    sum_{511<q<=Q} 1/(q-1)^3       <= 0.000000271859337579.

For q>Q even the sum over all integers costs at most
1/[2(Q-1)^2] in the last sum. Thus the discarded weight, even
without a prime cutoff, is bounded by the cubic sum times
333/(3/5)^3. The surviving early weight on good smooth points
is strictly greater than

    R = 0.036.

All bounds use only smooth density and singleton labels, so the
same R holds if arbitrary mixed labels are subsequently considered.

## Step 2: mean logarithmic cost of late singleton axes

For q>511 and q<=Q let N_q(n) count the 7-smooth divisors d of n
with gcd(2dq+1,15015)=1. Here t=q mod 15015 is a unit.
The uniform aligned earlier valuation law, after stripping parity,
is geometric at 2,3,5,7 with total mass 1/2. The first power of q
in the aligned X_q contributes at most N_q/q. All higher powers
together contribute at most tau(n)/(q(q-1)), even without a test
on the primality of the successor.

For every q>511, convex alignment therefore gives

    E (alpha_q - 5/q)_+
       <= F_5(q mod 15015)/q + (35/16)/(q(q-1)),

where F_5(t) is (1/2) times the expectation of (N_t-5)_+
under independent smooth geometric exponents.
The same inequality holds on the whole smooth period, so its
bound can be used on any weighted subset of smooth holes.

Compute F_k(t) for k=0..40, for all 5760 unit residues t.
For exponents (a,b,c,d) in the box 0..20,0..12,0..8,0..6,
use a four-dimensional prefix sum of the indicator
gcd(2*t*2^i*3^j*5^k*7^l+1,15015)=1. The geometric atom
probability is exactly 48/(2^(a+1)3^(b+1)5^(c+1)7^(d+1)).
Outside the box charge the full remaining moment of tau,
with total E tau/2 =35/16. Round the resulting F_k(t) upward
at scale 10^12. The reversed-axis implementation reproduces
the entire 5760-row table byte for byte. Intermediate integer
numerators fit in 128 bits: the largest scaled upper numerator
is at most 35 * 2^21 * 3^13 * 5^9 * 7^7 * 10^12 < 2^128.

Sieve all primes through Q=2^29 (exact count 28,192,750, including
the primes <=511). Split each dyadic interval into 32 subintervals
and count primes by residue mod 15015. Substitute the lower
endpoint l for q in denominators; the implementation actually
uses the conservative smaller denominator l-k for the first
term, and (l-k)(l-1) for the second term. Round everything up.
Thus the total excess for k=5 and q>511 satisfies

    E = sum_q E (alpha_q - 5/q)_+ <= 0.176696408936.

No asymptotic prime distribution estimate is assumed.

## Step 3: direct density, including the mixed-price criterion

On the good smooth set all late axes have alpha_q<=3/5.
Their unconditioned survival fractions 1-alpha_q multiply,
as singleton constraints depend on disjoint coordinates.
Their normalized surviving distributions have conditional
density at most 5/2 relative to uniform.

If mixed classes are present, give each remaining coordinate
its conditional surviving distribution, including the early
axis measure. For each smooth point x let beta(x) in [0,1] be
the fraction of this singleton-surviving measure that survives
all mixed classes after conditioning. A mixed label of modulus
m costs at most (5/2)^omega_{>7}(m)/m, by conditional density
bound on each prime coordinate and the uniform measure on the
smooth condition. Let L be the sum of these upper prices over
the actually chosen mixed labels. By the union bound,

    M = integral_good w(x) beta(x) dx >= R-L.

This identity already gives theorem 3: an exact cover leaves
zero mass after all labels, hence necessarily L>0.036, for
every finite system (all late bad states were charged, including
primes beyond Q). This does NOT impose a bound on L itself.

For the finite prime cutoff, define
    Z(x) = sum_{q>511} -log(1-alpha_q(x)).
The ordinary uncovered density is at least
    (1/D) integral_good w(x) beta(x) exp(-Z(x)) dx.
The factor 1/D is valid because the early uniform surviving
fraction is at least its retained early mass divided by the
product of early caps. Jensen's inequality yields
    U >= (M/D) exp(- integral w beta Z / M).

For 0<=a<=3/5,
    -log(1-a) <= a + (9/10)a^2.
The ratio (-log(1-a)-a)/a^2 is increasing by its power series,
and at 3/5 the bound follows from log(5/2)<231/250, itself
certified by a finite positive Taylor sum of exp.
Since 0<=w beta<=1,

    integral w beta Z
      <= 5 M sum_{q>511} 1/q + E + (9/10)(105/4) sum_{q>511}1/(q-1)^2.

Combine the verified rational data. The function
M exp(-A/M) is increasing for M>0 and A>=0.
For L=0, take M>0.036; the exponent above is less than 11,
and exp(11)<60000. Thus U >0.036/(2300*60000),
which is theorem 1.
For L<=1/500, take M>0.034; the exponent is less than 56/5,
and exp(56/5)<74000. Thus U >0.034/(2300*74000),
which is theorem 2. Both exponential comparisons are certified
by the rational power series plus a geometric upper bound on
the remaining terms in verify.py.

The cube screening and alignment estimates come from the earlier
computer-assisted 7-smooth density and cubic-tail results. No
end-to-end Lean verification is claimed here. An unrestricted
family with large mixed price can meet the necessary condition,
and the full universal density target remains open.

## Replay

The two input mathematical archives are:
- EP273_Rectangle_20261227.zip, notably TWOAXES.md, TwoAxes.py,
  the smooth density computation, and ProductGap.lean;
- EP273_Screened_Cubic_20261227.zip, notably the smooth-screened
  moment calculation and the finite density test.

The local computations have been run and checked:
- axiswheel.cpp and axiswheel2.cpp (reverse prefix-sum axes)
  reproduce the same exact sieve table, with UBSan.
- axesum.cpp with UBSan and axesum0.cpp match every C>=1 column;
  the latter also computes C=0. Only C=5 is needed.
- prime_moments.cpp was run with the sanitizer, and the total
  prime count is cross-checked against the previous exact
  PrimeCount.cpp table for pi(2^29).
- verify.py uses exact fractions and rational Taylor bounds,
  with the earlier verified rho upper bound stated explicitly.

Run bash check.sh. This reproduces the new arithmetic, but does
not independently rebuild the earlier density theorem or formal
Lean developments.

### Repository packaging

The large deterministic table is intentionally not checked into the
repository. The local check script regenerates it in a temporary
directory, compares its original SHA-256, and then verifies the
compact reference outputs. The mathematical statement and inputs
are unchanged from the checked private certificate. These scripts
are optional computational supplements, not inputs to the Lean
check. See the [research index](../README.md).
