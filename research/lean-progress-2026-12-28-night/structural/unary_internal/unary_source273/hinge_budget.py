"""Actual direct unary hinge bound using matched finite pivot exponent law."""
from fractions import Fraction as F
from pathlib import Path
from math import prod,ceil
import json
O=Path(__file__).resolve().parent;S=O.parent/'fast_latest'
r=json.loads((S/'rowwise_pure_receipt.json').read_text());M=r['M'];D=10**15;W=10**18
j=json.loads((S/'paired.json').read_text());masses=[x[2]for x in j]
for line in (S/'fast.log').read_text().splitlines():
 if line.startswith('increase '):
  _,i,*v=line.split();masses[int(i)]=max(masses[int(i)],int(v[-1]))
assert min(masses)>=M and len(j)==80
B1=F(994601930807443,242165691187200)
lines=(O/'hinge.log').read_text().splitlines();mt=int(lines[0].split()[-1]);miss=B1-F(mt,W);assert miss>=0
print('missing first moment',miss)
G={}; caps={}
for l in lines[1:]:
 a=l.split();q,b,d,c=map(int,[a[1],a[3],a[5],a[7]]);caps[q]=c;v=list(map(int,a[8:]));assert len(v)==24
 g=[]
 for i,(_,profiles,_) in enumerate(j):
  assert all(len(z)==24 and all(0<=u<=192 for u in z)for z in profiles)
  aa=min(sum(x*y for x,y in zip(z,v))for z in profiles)
  # same actual inner row; scale to its M submeasure. Missing mass linear bound
  # uses larger unscaled error, independent of row.
  g.append(F(aa*M,192*W*masses[i])+F(c,100)*miss*(b+1)*(d+1)/(q-1))
 G[q,b,d]=g
rows=r['prefix']+[[q,c,[v]*80]for q,c,v in r['suffix']]+[[65537,150,[r['tail']]*80]]
AC={31:F(212,100),37:F(218,100)}
for H in [[31],[31,37]]:
 law=[([h,F(1)-AC[h]/h,AC[h]*(h-1)/h**2,AC[h]*(h-1)/h**3])for h in H]
 from itertools import product
 pat=[(e,prod(law[i][1+x]for i,x in enumerate(e)))for e in product(range(3),repeat=len(H))]
 pzero=next(w for e,w in pat if sum(e)==0)
 tm=prod(1+AC[h]/(h-1)for h in H)-sum(w*prod(1+x for x in e)for e,w in pat)
 print('H',H,'zero',pzero,'omitted moment',tm)
 # Actual direct upper first residual pure-empty price, per row.
 T={}
 for q,c,vs in rows:
  if q in H:continue
  if q in caps:assert caps[q]==c
  pp=[]
  for e,pr in pat:
   if sum(e)==0:continue
   k=(q,e[0],e[1]if len(e)>1 else 0)
   if k not in G:pp=None;break
   pp.append((pr,G[k]))
  if pp is None:continue
  T[q]=[pzero*v+D*(sum(pr*g[i]for pr,g in pp)+F(c,100)*B1*tm/(q-1))for i,v in enumerate(vs)]
 for k in range(5,13):
  R=[0]*80;B=[0]*80;tail=0;bt=0
  for q,c,vs in rows:
   if q in H:
    for i,v in enumerate(vs):R[i]+=v;B[i]+=v
    continue
   a=F(c,100);s=F(k,q);assert a*s<1
   f=1/(1-a*s)
   if q>251:
    tail+=ceil(vs[0]*f);bt+=ceil(vs[0]*f)
    continue
   for i,v in enumerate(vs):
    p2=f*v
    first=min(p2,T[q][i])if q in T else p2
    R[i]+=ceil((p2+first)/2);B[i]+=ceil(p2)
  RR=[x+tail for x in R];BB=[x+bt for x in B]
  i=max(range(80),key=RR.__getitem__)
  print('H',H,'k',k,'row',i,'reserve',M-RR[i],'all beta1 reserve',M-max(BB),'low q direct prices',len(T))
  if k in [7,8,10,12]:print('row72 low first costs',[(q,int(T[q][72]))for q in sorted(T)[:8]])
