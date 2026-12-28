#!/usr/bin/env python3
"""Exact independent finite stress checks for combined cap majorant.
Main proof is analytic; these checks verify all rational branches and lattice
composition on many shared raw increasing supermodular functions.
"""
from fractions import Fraction as F
import random,itertools
rng=random.Random(273)
def beta(c,z):return c if z>=1-1/c else 1/(1-z)
def phi(c,z):return max(0,c*z-c+1)
def K(c,z,f0,d):
 h=max(0,c-1-c*z);b=beta(c,z)
 return phi(c,z)+f0+max(b*d,c*d-h)
# Branch inequalities, monotonic and convex increments, increasing differences.
n=0
for c in map(F,['1.2','1.5','2.12','2.18','2.23','3','5']):
 zs=sorted(set([F(i,20)for i in range(0,61)]+[1-1/c]));ds=sorted(set([F(i,20)for i in range(0,81)]+[1/c]))
 for d in ds:
  ys=[K(c,z,F(0),d)for z in zs]
  assert all(phi(c,z)+beta(c,z)*d<=y<=phi(c,z)+c*d for z,y in zip(zs,ys))
  assert all(a<=b for a,b in zip(ys,ys[1:]))
  sl=[(b-a)/(y-x)for a,b,x,y in zip(ys,ys[1:],zs,zs[1:])];assert all(a<=b for a,b in zip(sl,sl[1:]))
 for z in zs:
  ys=[K(c,z,F(0),d)for d in ds]
  sl=[(b-a)/(y-x)for a,b,x,y in zip(ys,ys[1:],ds,ds[1:])];assert all(0<=a<=b<=c for a,b in zip(sl,sl[1:]))
 for z1,z2 in zip(zs,zs[1:]):
  inc=[K(c,z2,F(0),d)-K(c,z1,F(0),d)for d in ds]
  assert all(a<=b for a,b in zip(inc,inc[1:]))
  n+=len(ds)-1
print('exact branch/increasing differences comparisons',n)
# Shared raw f on 4 earlier bits and two nested p-incidence bits.  Each term
# either positive monomials or a positive hinge of nonnegative modular sum.
# These are all increasing supermodular. Generate z also supermodular.
pairs=list(itertools.product(range(16),repeat=2));checks=0
for t in range(500):
 p=rng.choice([31,37,41,43]);c=F(rng.randint(120,280),100)
 terms=[(rng.randrange(64),F(rng.randrange(50),1))for j in range(9)]
 hterms=[([rng.randrange(10)for j in range(6)],rng.randrange(30))for k in range(6)]
 def fv(x):return sum(w for a,w in terms if x&a==a)+sum(max(0,sum(w for j,w in enumerate(v)if x>>j&1)-r)for v,r in hterms)
 zterms=[(rng.randrange(16),F(rng.randrange(30),100))for j in range(7)]
 z=[sum(w for a,w in zterms if x&a==a)for x in range(16)]
 f0=[fv(x)for x in range(16)];f1=[fv(x|16)for x in range(16)];f2=[fv(x|48)for x in range(16)]
 d=[F((p-1)*(b-a)+(e-a),p*p)for a,b,e in zip(f0,f1,f2)]
 k=[K(c,y,a,b)for y,a,b in zip(z,f0,d)]
 for x,y in pairs:
  i=x&y;j=x|y
  df0=f0[i]+f0[j]-f0[x]-f0[y];dd=d[i]+d[j]-d[x]-d[y]
  assert df0>=0 and dd>=-F(df0,p)
  assert k[i]+k[j]>=k[x]+k[y]
  if i==x:assert d[x]<=d[y] and k[x]<=k[y]
  checks+=1
print('exact composed lattice comparisons',checks)
