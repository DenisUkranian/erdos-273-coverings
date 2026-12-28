from fractions import Fraction as F
from pathlib import Path
from bisect import bisect_right
from math import ceil,prod
import json
O=Path(__file__).resolve().parent;S=O.parent/'fast_latest'
R=json.loads((S/'rowwise_pure_receipt.json').read_text());M=R['M'];C=F(R['C']);L=10**15
B1=F(994601930807443,242165691187200)
H={};caps={}
for l in (S/'multi.log').read_text().splitlines():
 a=l.split()
 if a[0]=='h':H[int(a[1])]=int(a[2])
 if a[0]=='q':caps[int(a[1])]=int(a[2])
hs=sorted(H);w=[0]*(len(hs)+1);s=w.copy()
for i in range(len(hs)-1,-1,-1):z=hs[i];w[i]=w[i+1]+H[z];s[i]=s[i+1]+H[z]*z
def price(n,d,u):
 i=bisect_right(hs,u*d//(1000*n));v=1000*n*s[i]-u*d*w[i]
 return max(0,(v+1000000*d-1)//(1000000*d))
E={}
for l in (S/'orders.log').read_text().splitlines():
 a=l.split()
 if a[0]=='n':E[int(a[1])*10]=int(a[a.index('cost')+1])
T={}
for l in (O/'higher_rank_excess.log').read_text().splitlines():
 a=l.split()
 if a[0]=='trip+':T[int(a[1])]=int(a[-1])
j=json.loads((S/'paired.json').read_text());masses=[a[2]for a in j]
for l in (S/'fast.log').read_text().splitlines():
 if l.startswith('increase '):
  _,i,*v=l.split();masses[int(i)]=max(masses[int(i)],int(v[-1]))
lines=(O/'triple_hinge.log').read_text().splitlines();delta=B1-F(int(lines[0].split()[-1]),10**18);assert delta>=0
rows={t:[v]*80 for t,v in T.items()}
counts={t:0 for t in T};credit={t:[0]*80 for t in T}
for l in lines[1:]:
 a=l.split()
 if len(a)!=32:continue
 p,q,r,t=map(int,[a[1],a[3],a[5],a[7]])
 if t not in T:continue
 n=prod(caps[x]for x in [p,q,r]);d=1000000*(p-1)*(q-1)*(r-1)
 orig=price(n,d,t);v=list(map(int,a[8:]));assert len(v)==24
 for i,(_,profiles,_) in enumerate(j):
  z=min(sum(x*y for x,y in zip(a0,v))for a0 in profiles)
  actual=ceil(F(z*M,192*1000*masses[i])+delta*F(n,d)*L)
  save=max(0,orig-actual);rows[t][i]-=save;credit[t][i]+=save
 counts[t]+=1
for t in T:print('threshold',t,'triples matched',counts[t],'worst refined excess',max(rows[t]),'row72 savings',credit[t][72],flush=True)
(O/'refine_triples.json').write_text(json.dumps(dict(rows=rows,credit=credit,counts=counts),separators=(',',':')))
# Combine heterogeneous pair / higher-rank counts; fixed pointwise common envelope.
for np,nt in [(3,1),(2,1),(1,2),(0,3),(1,1)]:
 for k in [0,1,2,3,4,5]:
  best=None
  for hp,pr in E.items()if np else [(0,0)]:
   for ht,tr in rows.items()if nt else [(0,[0]*80)]:
    h=F(np*hp+nt*ht,1000)
    if h>=1:continue
    gamma=1/(1-h);a=[ceil(gamma*(pr+v))for v in tr];tail=0
    for q,c,vs in R['prefix']:
     f=max(gamma,1/(1-F(c*k,100*q)))
     for i,v in enumerate(vs):a[i]+=ceil(f*v)
    for q,c,v in R['suffix']+[[65537,150,R['tail']]]:tail+=ceil(v*max(gamma,1/(1-F(c*k,100*q))))
    gap=M-max(a)-tail;v=(gap,hp,ht,a.index(max(a)),gamma)
    if best is None or v>best:best=v
  print('counts',np,nt,'k',k,'best',best,'density',int(best[0]/C)if best[0]>0 else 0,flush=True)
