# EP273 — universal mixed-prime interaction obstructions

## Scope and results

A family consists of one residue class for each of finitely many distinct
moduli m=p-1, where p>=5 is prime. A rough prime means a prime greater
than 7. The **interaction graph** joins two rough primes if they divide
the same selected modulus. Isolated vertices are allowed.

The following are necessary for any full cover, without a bound on
the number, size, exponents or largest prime factors of the moduli.

* Its interaction graph is not a forest. The maximum mass loss for
  every forest is at most 0.079381777630173.
* Its interaction graph has vertex-cover number at least three. In
  particular, for **every** two rough primes r,s there must be a
  modulus containing at least two distinct rough primes outside
  {r,s}. The maximum loss when two anchors meet every edge is
  0.093777874206202.
* For a rough prime q, let P(q) be the set of smaller rough primes
  appearing in any modulus whose **largest** prime is q. There must
  be a q<=2^20 with |P(q)|>=3.
* In fact, for every selection of at most two smaller rough primes
  A(q) for each q, call a modulus exceptional if its largest prime
  is q and it contains a smaller rough prime outside A(q).
  Set c_p=1 for p<=7, 37/20 for 11<=p<=151, and 3/2 thereafter.
  Define w(m)=prod_{p|m} c_p / m. Every full cover satisfies
       sum_{m exceptional} w(m) > 0.01056.
  The sum restricted to P+(m)<=2^20 is >0.00430, regardless of
  the number or structure of the remaining moduli.
* Choosing A(q)={11,13} intersected with primes smaller than q,
  every cover must contain at least **three distinct moduli** with
  two or more distinct primes >=17 and P+(m)<=2^24.

These are structural restrictions on unrestricted mixed configurations.
They are not a proof that the unrestricted mixed configurations are
impossible. The original problem remains OPEN. No profile-ledger
exclusions or end-to-end Lean verification are claimed.

## 1. Mathematical inputs and joint coordinate order

We use the proved smooth density input U_7>=481/5000 in DENSITY.md
of EP273_Universal_20261227.zip, and the aligned loss and capped
redistribution lemma in NINE.md of that archive. The screened smooth
cubic moment from EP273_Screened_Cubic_20261227.zip is <333.
The latter certificate gives the exact table SmoothSieveMoment.tsv
and verifies its 84227 entries with two independent constructions.

Work on the full CRT prime-power period of the family, starting from
the uniform smooth survivor set. Expose rough coordinates in **any**
order. Each label is assigned to its last exposed rough coordinate q,
not necessarily its numerically largest one. On each prefix its
deleted fraction alpha is bounded by the sum of q^-j over matching
labels 2d q^j. Redistribute among survivors with conditional cap c_q;
the lost mass is at most (c_q alpha-c_q+1)_+.

The alignment lemma is valid in an arbitrary exposure order: apply it
backwards to earlier coordinates and use the tails c_p/p^e at exponent
e>0. Every label requires even modulus, so stripping the first factor
of 2 leaves the aligned exponent law of total mass 1/2, with independent
coordinates and atoms 1-c_p/p at zero and c_p(p-1)/p^(e+1) at e>0.
All smooth caps are one. If only a specified set of earlier rough
coordinates can occur among the labels assigned to q, all the other
coordinates integrate out in this upper estimate. The earlier primes
need not be smaller than q. The CRT proof, alignment and all moment
formulae depend only on the exposure order, not on numeric ordering.

For any given coordinate q, all available smooth coordinates and
allowed earlier rough coordinates can be inserted even if absent
from the actual period. The upper load is the sum over d dividing n
and j>=1 with 2d q^j+1 prime, and q absent from d.

## 2. Finite first-moment clipping

For any finite allowed set of earlier rough axes, the aligned first
moment before primality screening is
   E(tau(n))=1/2 prod_p(1+c_p/(p-1)).
The load before screening is tau(n)/(q-1).
For d<=Y and 1<=j<=3 we exclude 2d q^j+1 only when a prime
ell<=3001 is a proper divisor. The residue sieve marks d modulo ell,
skipping the case 2d q^j+1=ell. Let R(d) be the sum of rejected
q^-j, and X*(n)=tau(n)/(q-1)-sum_{d|n}R(d).
Then an upper charge is

 c_q E(tau)/(q-1) - c_q sum_{d<=Y} T(d) R(d)
  - sum_{n<=Y} pi(n) min(c_q X*(n),c_q-1),

where T(d)=prod_{p|d}c_p/(2d).
This is the positive-part identity, dropping only nonnegative
deductions beyond Y. Exponent tuples with n<=Y are enumerated once.
The rejection sums over divisors are computed by ordered additions
along each prime axis. First moments and positive terms are rounded
up, probabilities and both nonnegative deductions down. All numerical
units here are 10^-15. The program uses integer arithmetic and UBSan.

A second valid charge is
   4 c_q^3 W3/(27(c_q-1)^2 (q-1)^3)
where W3=E[(H_s tau(n_rough))^3].
The coefficient is the maximum of (c_q x-c_q+1)_+/x^3 for x>=0.
The screened smooth H_s is the maximum divisor count passing the
wheel gcd(2 d t+1,105)=1 over units t; it applies for every earlier
rough divisor and q-power, even for q out of numeric order.
Its smooth cubic moment is <333. Inserting another earlier rough
prime p multiplies W3 by
   1+c_p(7p^2-2p+1)/(p-1)^3.
Each code chooses the minimum of independent valid charges.

## 3. The forest and two-anchor results

For a forest, root each tree and expose parents before children.
Each rough coordinate has at most one earlier neighbor. A modulus
with >=3 distinct rough primes would create a triangle, so this
ordering includes every label. Use c=2 through 151 and 3/2 afterwards.
For each q<=151, enumerate every possible prior prime p<=151 other
than q (and the empty case). For p>151 use the least such prime 157
with cap 3/2; for d containing this proxy omit all primality
rejections because the actual identity may differ. This dominates the
actual exponent tails and all untested labels. For each q take the
largest of the legal estimates over choices of p.

For q>151, a single earlier rough prime has a moment factor at most
that of 11 with cap 2. Sum its cubic cost through 2^20, then use
the integral bound for the remaining integers, not just primes.
This gives 0.079381777630173, below 0.0962. The positive gap is
0.016818222369827. Thus forest covers are impossible.

For a vertex cover of at most two primes, insert dummy anchors as
needed to have two distinct primes, expose the two anchors first
(smaller first), then all other rough primes. Every nonanchor can
only have the two anchors among earlier coordinates. For a fixed
anchor pair, the first anchor has no earlier rough coordinate and
the second has only the first. In twocore.cpp the sums are accumulated
for each pair separately, and their maximum is taken at the end,
not independently per q. For anchors above the finite cutoff 127,
use the first one or two primes above 127 as identity-free proxies
with cap 3/2, dropping all rejections involving a proxy. Distinct
actual primes in increasing order stochastically dominate neither
smaller proxy tails. Use cap 37/20 through 127 and 3/2
beyond. For q>127 two prior exponent axes are dominated by 11 and
13 with cap 37/20. The short divisor law of Section 4 and the cubic
estimate bound all these q. The worst anchor pair is (11,13).
Combined upper charge is 0.093777874206202, a gap >0.00242.
An independent permissible cap schedule 7/4 gives
0.093792088385689, also below 0.0962.

## 4. Two predecessors in increasing prime order

Expose primes in their numeric order, set cap 37/20 through 151 and
3/2 after 151. Retain all labels whose smaller rough prime factors
are contained in a selected set A(q) of at most two primes. For each
q<=151 take the maximum of the first-moment clipped and cubic
minimum charges over every 0-, 1- or 2-element earlier-axis set.
In degreelaw.cpp every such set is visited exactly once.

At q>151 the earlier axes are dominated by the two distinct primes
11,13 under cap 37/20. The new short divisor law gives a better
bound than the cubic moment alone. Let H_s be the above screened
smooth divisor bound. Enumerate its distribution from the finite
box in SmoothSieveMoment.tsv using downward-rounded geometric
atom masses (total initial mass 1/2). For its entire first moment
start with E[tau_s]=35/16 and subtract the nonnegative deductions
(tau_s-H_s)*pi_lower for enumerated atoms. Thus the retained
distribution is a lower bound and the total first moment is an
upper bound. Keep products H_s*tau(n_rough) up to 8192 and insert
the two earlier geometric exponents; all atom updates round down.
Update the full first moment correspondingly upward. The clipped
first-moment upper bound is now computed using a prefix sum of the
lower atom masses, dropping any clipping outside 8192.
It dominates the actual screened load for every allowed axis set,
including smaller sets. Take the smaller of this and the cubic
bound through 2^20. Beyond that cutoff the cubic integral bound
uses the (conservatively repeated maximum) prior-axis moment.
This yields the global upper charge 0.085639447489231.
A separate permissible schedule with 7/4 through 151 is also
certified, 0.086616851329977.

Thus the remaining measure on the entire period after deleting
only retained labels has mass >=0.0962-0.085639447489231.
For every cylinder of modulus m its mass is <=prod_{p|m}c_p/m:
iterate conditional coordinate caps, summing untested coordinates
using total conditional mass at most one. Consequently deleting
all exceptional labels loses at most the sum of these prices.
A genuine cover must spend >0.01056 in exceptional labels, for
**every** selection A(q).

## 5. Localizing the obstruction

We need not assume any structural restriction at q>Q. With the
same cap schedule as Section 4, bound every q>Q using the full
screened cubic moment of ALL earlier rough primes, beginning at
W3=333. The product recurrence and charge (coefficient 2 for cap
3/2) are evaluated through N=2^24. In fulltail.cpp the weight is
scaled by 10^9 and rounded upward, loss units 10^-15; multiplication
has explicit overflow checks. The sieve count is 1,077,871.

For all primes in (n,2n], n=2^s, there are at most 2n/s, from the
product of these primes dividing the central binomial coefficient.
The local factor is <=1+(21/2)/(p-4), since
(7p^2-2p+1)/(p-1)^3 <=7/(p-4).
For s>=24 the product growth in that block is <=
exp(21n/(s(n-3)))<3. The same bound holds for every subsequent
block. Using end-of-block moments, the cubic loss in successive
blocks is bounded by 12 W (3/4)^i/(s n^2). Sum the geometric
series to obtain 48 W/(s n^2) beyond N. No assumption about
finiteness bounds on the actual cover enters this uniform estimate.

The total full tail above Q=2^20 is <0.006258245970459 + 10^-15.
The total above Q=2^24 is <=0.002100470728324.
Charge the two-predecessor loss through Q using its entire global
upper bound, then add the unrestricted tail (deliberately double
charging any overlapping tail only as an upper bound). Any covering
must therefore have exceptional price through 2^20 greater than
0.00430. If every q<=2^20 had at most two smaller contributing
rough primes, choose those as A(q), making this price zero. This
is impossible.

Choosing A(q)={11,13} intersected with primes less than q, the
exceptions are exactly the labels containing at least two distinct
rough primes >=17. Through 2^24 the exceptional price is greater
than 0.00846. For moduli with two rough factors and m>5000 the
price is <=(37/20)^2/5000. For three or more rough factors including
two >=17, the price is <=(37/20)^3/(2*11*17*19): each additional
rough factor decreases the bound. Direct trial division of all
even m<=5000 verifies that the largest two available prices are
at moduli 646 and 1102. Their sum is
0.008403704494501976..., smaller than 0.00846.
Hence at least three distinct qualifying labels are necessary
even within the stated finite prime cutoff.

## Replay

Run bash check.sh from this directory. Checks are entirely integer
or exact rational arithmetic, and compare replay outputs to the
saved tables. The smooth density and screened moment theorem are
the prior mathematical inputs cited above, not re-proved end-to-end
here. No publication or external submission is made.

### Repository packaging

The large deterministic table is intentionally not checked into the
repository. The local check script regenerates it in a temporary
directory, compares its original SHA-256, and then verifies the
compact reference outputs. The mathematical statement and inputs
are unchanged from the checked private certificate. These scripts
are optional computational supplements, not inputs to the Lean
check. See the [research index](../README.md).
