"""Actual unconditional unary-return price, conditional only on T_p<=k/p for nonpivots."""
from fractions import Fraction as F
from pathlib import Path
from math import prod,ceil
import json
O=Path(__file__).resolve().parent
P=[2,3,5,7,11,13,17,19,23,29];C=[F(1)]*4+[F(x,120)for x in [200,205,209,196,234,235]]
mom=[F(1,2)*prod(1+c*s(p)for p,c in zip(P,C))for s in [lambda p:F(1,p-1),lambda p:F(3*p-1,(p-1)**2),lambda p:F(7*p*p-2*p+1,(p-1)**3)]]
lines=(O/'mixed_moment.log').read_text().splitlines();mt=list(map(int,lines[0].split()[5:]))
assert len(mt)==3
W=10**18;D=10**15
missing=[m-F(t,W)for m,t in zip(mom,mt)]
assert min(missing)>=0
print('moment missing',*[str(x)for x in missing],*[float(x)for x in missing])
Q={}
for line in lines[1:]:
 _,q,_,h,*ms=line.split();q,h=int(q),int(h);Q[q,h]=[F(int(v),W)+missing[j]/((q-1)**(j+1)*(h-1))for j,v in enumerate(ms)]
receipt=Path(__file__).resolve().parents[1]/'fast_latest/rowwise_pure_receipt.json'
r=json.loads(receipt.read_text());M=r['M'];rows=r['prefix']+[[q,c,[v]*80]for q,c,v in r['suffix']]+[[65537,150,[r['tail']]*80]]
AH={31:F(212,100),37:F(218,100)}
for H in [[31],[31,37]]:
 for k in range(5,13):
  base=[0]*80;tot=[0]*80;zz=[0]*80
  pp=[];tail=[0,0,0]
  for q,c,vs in rows:
   a=F(c,100);s=F(k,q)
   if q in H:
    for i,v in enumerate(vs):base[i]+=v;tot[i]+=v;zz[i]+=v
    continue
   assert a*s<1
   purefac=(1+1/(1-a*s))/2
   # Extra unary charge as min of nonnegative same-source polynomial and old worst saturated price.
   if all((q,h)in Q for h in H):
    ms=[sum(AH[h]*Q[q,h][j]for h in H)for j in range(3)]
    if len(H)==2:
     ms=[u+AH[31]*AH[37]*mom[j]/(30*36*(q-1)**(j+1))for j,u in enumerate(ms)]
    bd,j=min((m/(1-s)**j,j)for j,m in enumerate(ms))
    extra=a*bd/2*D
   else:extra=None;j=-1
   addfac=a*s/(2*(1-a*s))
   if q>251:
    v=vs[0];u=addfac*v
    if extra is not None:u=min(u,extra)
    tail[0]+=ceil(v*purefac);tail[1]+=ceil(v*purefac+u);tail[2]+=ceil(v*purefac+addfac*v)
    continue
   for i,v in enumerate(vs):
    base[i]+=ceil(v*purefac)
    u=addfac*v
    if extra is not None:u=min(u,extra)
    tot[i]+=ceil(v*purefac+u)
    zz[i]+=ceil(v*purefac+addfac*v)
   if q<=251:
    pp.append((q,j,float(extra or 0),float(addfac*vs[72])))
  base=[v+tail[0]for v in base];tot=[v+tail[1]for v in tot];zz=[v+tail[2]for v in zz]
  i=max(range(80),key=tot.__getitem__)
  print('H',H,'k',k,'row',i,'base reserve',M-max(base),'actual unary bound reserve',M-tot[i],'vs unconstrained β1',M-max(zz))
  if k in [8,10,12]:print('unary row72',pp[:12])
