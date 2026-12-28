"""An explicit noncover for testing which conditions can suffice."""
from itertools import combinations
from math import isqrt
from fractions import Fraction as F
if not __debug__:raise RuntimeError
def prime(n):
 if n<2:return False
 if n%2==0:return n==2
 return all(n%i for i in range(3,isqrt(n)+1,2))
D=166320
P=[p for p in range(31,252)if prime(p)]
assert len(P)==44
ds=[d for d in range(1,D+1)if D%d==0]
family={}
def add(m,a):
 assert 0<=a<m and m not in family and prime(m+1)and a!=0
 family[m]=a
for p in (11,13,17,19,23,29):
 d=next(d for d in [1,2,3,4,5,6,7,8,9,10,12,14,15]if prime(2*d*p+1))
 add(2*d*p,3)
for p,q in combinations(P,2):
 n=0
 for d in ds:
  m=2*d*p*q
  if not prime(m+1):continue
  n+=1
  a=2*d*(n*pow(2*d,-1,p*q)%(p*q))
  assert a%p==n==a%q and (2*D)%(2*d)==0
  add(m,a)
  if n==12:break
 assert n==12,(p,q,n)
print('classes',len(family),'max m',max(family),'density',F(1,2*D))
print('deficiencies',[(k,len(P)*(len(P)-1)//2*(12-k))for k in (3,4,5,9,11)])
print('block ratio lower bound',F(12*85,2*251))

# Equal external digits 1 through 12 on an incident pair.
# For every surviving internal point, put 0 on every external axis.
assert all(a%p for m,a in family.items() for p in P if m%p==0)
assert all(a!=0 for m,a in family.items())
assert len(P)*(len(P)-1)//2*(12-5)==6622
