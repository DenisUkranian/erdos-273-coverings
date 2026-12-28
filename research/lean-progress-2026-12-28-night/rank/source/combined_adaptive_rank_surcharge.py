#!/usr/bin/env python3
"""Direct rank surcharge from exact external source plus early K* saving penalty.
No repeat of its completed K5,r10/11/12 results: shared replay here adds
r7,r8,r9, checks r10 and composes with new matched adaptive baseline.
"""
import sys
from pathlib import Path
from fractions import Fraction as F
from math import ceil
D=Path(sys.argv[1]).resolve();baseline=Path(sys.argv[2]).resolve();cut=int(sys.argv[3]);K=int(sys.argv[4]);assert K==5
final=next(l.split()for l in baseline.read_text().splitlines()if l.startswith('FINAL '));base=int(final[3]);assert base==22775667648587-int(final[1])
# Exact source functions, no changes to primality, caps or stage law.
sys.argv=sys.argv[:1];sys.path.insert(0,str(D));from rank import *
plans=[(K,r)for r in [7,8,9,10]];models=[specs(*pair)for pair in plans];direct=specs(0,2)
law=dict.fromkeys(pairs,0);law[0,0]=total=S;miss=0;costs=[0]*len(plans);full=0;snapshots={}
# Upper union bound on at least r-1 positive prior valuations. For adapt
# stages only, S(z,Delta)<=c-1; when no such positive count, surcharge 0.
coeff=[F(1)]+[F(0)]*10;penalty=[F(0)]*len(plans)
for q,n,a,b in group():
 if q<=cut:
  for i,(_,r)in enumerate(plans):penalty[i]+=M*F(a-b,b)*coeff[r-1]
  v=F(a,b*q)
  for j in range(10,0,-1):coeff[j]+=v*coeff[j-1]
 if q>=65537:
  if (q-1)&(q-2)==0:snapshots[(q-1).bit_length()-1]=(costs.copy(),full)
  law,total,miss=evolve(law,total,q,n,a,b);full+=price(law,miss,q,n,a,b,direct)
 for j,h in enumerate(models):costs[j]+=price(law,miss,q,n,a,b,h)
 if q<=65536:law,total,miss=evolve(law,total,q,n,a,b)
snapshots[29]=(costs.copy(),full)
assert costs[-1]==484091434611 and full==7612014559345
print('matched exact fixed rank costs',costs,'full',full,'early saving penalty',*[ceil(x)for x in penalty])
unit=sorted([F(a,b*q)for q,n,a,b in group()if q<65536],reverse=True);unit=unit[0]*unit[1]
tail=8453175642;large=17660877450
for i,(k,r)in enumerate(plans):
 best=None
 for ell,(x,f)in snapshots.items():
  rem=base-x[i]-(full-f)-tail-large-ceil(penalty[i])
  cand=(rem,ell,x[i],full-f)
  if best is None or cand>best:best=cand
 rem,ell,high,later=best
 if rem>0:
  t=ceil(F(rem,M)/unit)-1;density=int((rem-M*t*unit)/(C*(1-t*unit)))
 else:t=-1;density=0
 print('K',K,'rank',r,'ell',ell,'high',high,'higher q',later,'penalty',ceil(penalty[i]),'base reserve',base,'final reserve',rem,'at least D',t+1,'density',density,flush=True)
