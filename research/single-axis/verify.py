"""Directed rational certificate for finite singleton lower bound."""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
from TwoAxes import pure,smooth,passes,phi
from functools import reduce
from operator import mul
import TwoAxes as T
scale=10**12
caps={int(p):F(int(a),int(b))for p,a,b in (line.split()for line in open('caps.tsv'))}
assert set(caps)=={p for p in range(11,512) if all(p%d for d in range(2,isqrt(p)+1))}
assert max(caps.values())<=F(5,2)
T.cap=lambda p:caps[p]
base=smooth(3000000)
def ceil(x):return -(-x.numerator//x.denominator)
# independently checked each pure charge by omitting composite-successor witnesses only.
early=[ceil(pure(p,base)*scale)for p in caps]
B=F(sum(early),scale)
D=reduce(mul,caps.values(),F(1))
print('early prime count',len(caps),'loss upper',B, 'cap product <=',ceil(D))
n,s1,s2,s3=map(int,Path('prime_moments.log').read_text().split());assert n==28192653
s1,s2,s3=(F(x,10**18)for x in (s1,s2,s3))
# rho validated in previously delivered screened cubic archive.
rho=F(3411,10000);W3=F(1496495,1536)
assert rho*W3<333
# q>512 and finite Q=2^29: alpha>3/5, use uniform cubic bound
bad=333*s3/F(3,5)**3
# all q>2^29: bound by summing over all integers, cubic <= integral
unbounded_bad_extra=F(333,1)/F(3,5)**3 * F(1,2*(2**29-1)**2)
R=F(481,5000)-B-bad-unbounded_bad_extra
assert R>F(36,1000)
assert D<2300
# The first-moment excess on q>512, Q=2^29 uses mod 15015 screened loads.
rows=[list(map(int,line.split()))for line in Path('axesum0.tsv').read_text().splitlines()]
assert [a[0]for a in rows]==list(range(7,29))
assert rows[-1][1]==28192750
excess=F(sum(a[2+2*5]for a in rows if a[0]>=9),scale)
# E alpha^2 <= 105/4/(q-1)^2. For 0<=x<=3/5,
# -log(1-x)<=x+(9/10)x^2 (power series + monotonicity of the remainder ratio).
# log(5/2) < 231/250 follows from lower Taylor sum for exp(231/250)>5/2.
def partial_exp(x,k):
 term=F(1);s=term
 for j in range(1,k+1):
  term*=x/j;s+=term
 return s,term
assert partial_exp(F(231,250),8)[0]>F(5,2)
M2=F(105,4)*s2
A=5*s1+(excess+F(9,10)*M2)/F(36,1000)
assert A<11
def upper_exp(x,k):
 s,t=partial_exp(x,k);next_=t*x/(k+1)
 return s+next_/(1-x/(k+2))
assert upper_exp(F(11),70)<60000
lower=F(36,1000)/(2300*60000)
assert lower>F(188108,10**15)
print('reserve > 0.036; cap product < 2300; exponent < 11')
print('finite singleton uncovered density >',lower,float(lower))
# Extension: if mixed weighted price <= 1/500, residual mass > 0.034.
A2=5*s1+(excess+F(9,10)*M2)/F(34,1000)
assert A2<F(56,5) # 11.2
assert upper_exp(F(56,5),70)<74000
lower2=F(34,1000)/(2300*74000)
assert lower2>F(188108,10**15)
print('If mixed price <= 1/500 then density >',lower2,float(lower2))
print('PASS')
