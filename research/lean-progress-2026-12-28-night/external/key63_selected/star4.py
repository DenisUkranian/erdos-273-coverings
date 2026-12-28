"""Genuine distinct m=P-1 realizing a local five-axis obstruction. No global cover."""
from fractions import Fraction as F
from math import isqrt, prod
from pathlib import Path
import json
from tree import scale,K,coeff,knots
from verify import g,T,B,h
def prime(n):
 return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
def smooth(n):
 for p in (2,3,5,7,11,13,17,19,23,29):
  while n%p==0:n//=p
 return n==1
def indices(u):
 for d in range(1,100000):
  if smooth(d) and prime(2*d*u+1):yield d
 raise ValueError
ps=[31,37,41,43,47]
sizes=dict(zip(ps,[4,18,20,21,23]))
c=dict(zip(ps,[F(i,100) for i in (212,218,223,223,223)]))
classes={}
def add(qs,tuples):
 u=prod(qs)
 stream=indices(u)
 for residues in tuples:
  d=next(stream)
  m=2*d*u
  assert m not in classes and prime(m+1)
  a=sum(r*(m//p)*pow(m//p,-1,p) for p,r in zip(qs,residues))%m
  assert a%(2*d)==0 and [a%p for p in qs]==list(residues)
  classes[m]=a
for p in ps:add([p],[(i,)for i in range(sizes[p],p)])
for i,q in enumerate(ps[1:]):add([31,q],[(i,j)for j in range(sizes[q])])
y={p:c[p]*sizes[p]/p for p in ps}
v={p:c[31]*y[p]/31 for p in ps[1:]}
Z=sum(g(min(T,a))for a in y.values())+B*T*sum(max(0,a-h)for a in v.values())
R=F(94,100);Y=F(108,100);b=F(7,100)
Q=sum(max(0,Y-a)for a in y.values())+sum(max(0,a-b*(R+b))/(R+b)for a in v.values())
assert all(a>b*(R+b)for a in v.values())
J=max(0,4*b-Y+R)+sum(max(0,b-max(Y,y[p])+R)for p in ps[1:])
H=0
for q,j,w in json.loads((Path('order/plan.json')).read_text()):
 if q in ps:H+=F(w,10**7)*max(0,1-y[q]*(q-1)/(q-1+c[q]*j))
f=lambda x:scale*sum(k*max(0,F(t,100)-x)for k,t in zip(coeff,knots))
X=sum(f(a)for a in y.values())+K*sum(max(0,a-F(7,100))for a in v.values())
assert X<1
print('forest score',X,float(X))
assert Z<1 and Q<R<=Q+J and H<1
print('distinct moduli',len(classes),'max',max(classes),'all residues even',all(a%2==0 for a in classes.values()))
print('Z',Z,float(Z),'Q',Q,float(Q),'J',J,'order charge',H,float(H))
print('PASS')
