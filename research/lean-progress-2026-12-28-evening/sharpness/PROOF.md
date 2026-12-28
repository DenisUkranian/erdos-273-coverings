# Exact first-dummy mass improvement

Mathematical proof, not a claim that this module is already kernel checked.
Let P be a finite Cartesian probability measure with independent base
coordinates, each containing one distinguished dummy atom d_p. Let F be
the avoidance gate of arbitrary finite real-only mixed rectangles. For
any assignment, replacing a coordinate by its dummy cannot turn an
avoiding tuple into a forbidden tuple: any rectangle incident on that
coordinate becomes false, and every other rectangle is unchanged.

Write unnormalized finite integer-weight mass as M(f), with base total T,
coordinate total C_p and dummy atom weight D_p. For any nonnegative
function f depending only on the declared coordinates, suppose
f(x)<=f(update(x,p,d_p)) at every assignment. Put g(x)=f(update(x,p,d_p)).
Then g depends only on the other coordinates. On the dummy atom f=g,
so exact product factorization gives

  M(f*1_Dp)*T = M(g)*M(1_Dp),
  M(1_Dp)*C_p = T*D_p.

Multiply the first identity by C_p, substitute the second, cancel T,
and use M(g)>=M(f):

  M(f*1_Dp)*C_p >= M(f)*D_p.

As M(f)=M(f*1_Dp)+M(f*1_real_p), this is equivalent to

  M(f*1_real_p)*C_p <= M(f)*(C_p-D_p).

This is conditional dummy inflation/real deflation without division;
it remains valid when M(f)=0 or D_p is zero. In particular f may
include any specified real/dummy constraints on other coordinates,
or indeed any nonnegative constraints which are unchanged by replacing
p. No positive-association assumption is needed.

Fix a distinct order of coordinates. For p let pre(p) be its strict
prefix in that order and define

  Z=M(1_F), J_p=M(1_F*1_Dp),
  A_p=M(1_F*1_Dp*prod_{r in pre(p)} 1_real_r),
  B_p=prod_{r in pre(p)} C_r,
  R_p=prod_{r in pre(p)} (C_r-D_r).

Repeated real deflation, with f including F, the specified dummy p
and the as-yet unprocessed prefix real restrictions, yields
A_p B_p <= J_p R_p. Every newly deflated coordinate differs from p
and from all those prior restricted, so the monotonicity hypothesis
holds. The adaptive saturated theorem gives J_p Hden_p <= Z Hnum_p,
where Hnum/Hden=(1-g_p)_+. Therefore

  A_p Hden_p B_p <= Z Hnum_p R_p.

The ordered first-dummy gates partition the non-real part of F:
Z = Good + sum_p A_p, with Good=M(1_F prod_all 1_real).
For any positive common denominator K and nonnegative charge numerators
L_p satisfying

  K Hnum_p R_p <= L_p Hden_p B_p,

cancel the positive denominators Hden_p B_p to obtain A_p K<=Z L_p.
Summation proves the exact lower bound

  Good*K >= Z*(K-sum_p L_p)_+.

Unrounded, this is the claimed normalized estimate

  Good/Z >= 1 - sum_p h_p prod_{r in pre(p)}(1-d_r),

where h_p=(1-g_p)_+ and d_p=D_p/C_p. This is the very same conditional
real submeasure as in the prior saturated theorem, hence every previous
arbitrary-real-rectangle upper bound remains unchanged.

Optimal order: write h_i=t_i d_i. The local cost difference between
adjacent orders a,b and b,a is
  h_a+(1-d_a)h_b - h_b-(1-d_b)h_a
  = d_a d_b(t_a-t_b).
Earlier factors multiply this by a nonnegative constant; later factors
are identical because multiplication commutes. Sorting by nondecreasing
t minimizes the first-dummy charge. All h_i=0 cases cause no difficulty.

## Sharpness for abstract monotone dummy-pattern conditioning

Assume 0<d_i<1, sort 1<=t_1<=...<=t_n, and suppose the first-dummy
charge L=sum_i t_i d_i prod_{j<i}(1-d_j) is <=1. Let S be the set of
dummy coordinates under the independent Bernoulli base law. Construct
an increasing nonnegative density a(S) depending only on max(S), with
a(empty)=a_0. Write r_i=prod_{j>i}(1-d_j), and set a_n=t_n and,
backwards,

  a_i*r_i=t_i-sum_{j>i} a_j*d_j*r_j.

Then the conditional expectation of a(S), given i dummy, is exactly
t_i (all smaller indices disappear from the largest-index rule).
Algebra gives a_{i+1}-a_i=(t_{i+1}-t_i)/r_i>=0.
The conditional density restricted to i dummy is independent of every
smaller coordinate, so the expectation of a(S) on the first-i-dummy
part is exactly t_i*d_i*prod_{j<i}(1-d_j). The total expectation on
nonempty S is L. Set a_0=(1-L)/prod_j(1-d_j)>=0 to normalize E[a]=1.
Since t_1=E[a|1 dummy], the difference t_1-1 equals
prod_j(1-d_j)*(a_1-a_0), proving a_1>=a_0. Thus a is a valid monotone
nonnegative density and all first-dummy inequalities are equalities.
It can be converted to a monotone acceptance probability by dividing
by its finite positive maximum; conditioning restores the same density.
Consequently the sorted first-dummy bound is sharp in the abstract
monotone dummy-pattern class whenever its lower bound is nonnegative.
A strictly stronger theorem must exploit additional structure, e.g.
real rectangle geometry rather than dummy monotonicity alone. This is
not a counterexample or closure of EP273.
