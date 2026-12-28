#!/usr/bin/env python3
"""Independent exact bitset gate audit of representative smooth n states.
No reuse of producer divisor residue aggregation or triple count formulas.
"""
import sys,random
from math import gcd
from pathlib import Path
P=[2,3,5,7,11,13,17,19,23,29];C=[120]*4+[200,205,209,196,234,235];W=10**18
if sys.argv[1]=='make':
 N=10**9;v=[1]
 for p in P:
  for n in v[:]:
   while n<=N//p:n*=p;v.append(n)
 rng=random.Random(273);v=sorted(v);sel=sorted(set(rng.sample(v,200)+v[:30]+v[-30:]))
 print(*sel,sep='\n');sys.exit()
def calc(n):
 w=W//2;d=[1];k=n
 for p,c in zip(P,C):
  v=p;e=0;old=d[:]
  while k%p==0:k//=p;e+=1;d += [v*u for u in old];v*=p
  w=w*(p-1)*c//(p*120)if e else w*(p*120-c)//(p*120)
 assert k==1;w//=n
 counts=[];old=0;best=0
 for r in range(1,105):
  if gcd(r,105)!=1:continue
  A=[x for x in d if gcd(2*x*r+1,105)==1];m=len(A);old=max(old,m);counts.append(A)
 if old<=8:return old,old,w
 for A in sorted(counts,key=len,reverse=True):
  m=len(A)
  if m<=best:break
  sets=[]
  for p in P[4:]:
   b=[0]*p
   for j,d in enumerate(A):b[d%p]|=1<<j
   sets.append(b[1:])
  # exact minimum union of bad residue sets for first three wheels
  omit=min((a|b|c).bit_count()for a in sets[0]for b in sets[1]for c in sets[2])
  for j in range(3,6):
   extra=min(max(0,b.bit_count()-sum(max((a&b).bit_count()for a in sets[i])for i in range(j)))for b in sets[j]);omit+=extra
  omit=max(omit,max(min(a.bit_count()for a in s)for s in sets[2:]))
  assert 0<=omit<=m;best=max(best,m-omit)
 return old,best,w
n=0;improved=0
for line in Path(sys.argv[1]).read_text().splitlines():
 if not line.startswith('n '):continue
 _,v,a,b,w=line.split();v,a,b,w=map(int,(v,a,b,w));x=calc(v);assert x==(a,b,w),(v,x,a,b,w);n+=1;improved+=a>b
print('INDEPENDENT EXACT BITSET',n,'states',improved,'strict improvements')
