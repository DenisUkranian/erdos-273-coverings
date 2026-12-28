from math import prod,ceil,gcd
from fractions import Fraction as F
from moment_formula import fp
import subprocess
P=[2,3,5,7];E=[30,18,12,10];klist=[2,3,4];D=prod(p**(e+1)for p,e in zip(P,E))
W=[[ (p-1)*p**(m-e) for e in range(m+1)]for p,m in zip(P,E)]
C=[[0]*48 for _ in klist];old=[0]*3
units=[x for x in range(105)if gcd(x,105)==1]
n=0
with subprocess.Popen(['./resolved_screen'],stdout=subprocess.PIPE,text=True) as proc:
 for row in proc.stdout:
  a,b,c,d,*H=map(int,row.split());assert len(H)==48
  w=W[0][a]*W[1][b]*W[2][c]*W[3][d]
  tau=(a+1)*(b+1)*(c+1)*(d+1);assert max(H)<=tau
  for j,k in enumerate(klist):
   T=tau**k;old[j]+=w*(T-max(H)**k)
   for t,h in enumerate(H): C[j][t]+=w*(T-h**k)
  n+=1
 assert proc.wait()==0
assert n==31*19*13*11
for j,k in enumerate(klist):
 f=prod(1+fp(k,p)for p in P)
 r=1-F(min(C[j]),D)/f;oldr=1-F(old[j],D)/f
 print('rho',k,r,'approx',float(r),'prior',float(oldr),'argmax',units[C[j].index(min(C[j]))],flush=True)
 assert r<oldr
