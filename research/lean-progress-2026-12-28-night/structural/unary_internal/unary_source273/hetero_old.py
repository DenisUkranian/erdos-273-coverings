"""Rank-specific high-support thresholds using old exact generic support excess and separately computed higher-rank tail."""
from fractions import Fraction as F
from pathlib import Path
from math import ceil
import json
O=Path(__file__).resolve().parent;S=O.parent/'fast_latest'
R=json.loads((S/'rowwise_pure_receipt.json').read_text());M=R['M'];C=F(R['C'])
E={}
for l in (S/'orders.log').read_text().splitlines():
 a=l.split()
 if a[0]=='n':E[int(a[1])*10]=int(a[a.index('cost')+1])
T={}
for l in (O/'higher_rank_excess.log').read_text().splitlines():
 a=l.split()
 if a[0]=='trip+':T[int(a[1])]=int(a[-1])
assert E[100]==1154769726498 and 20 in T
# Pair excess <= all support excess at hp. Higher rank excess separately; double overcharge safe.
# np,nt = max pair and max higher support counts. For common case B with total<=2,
# at most1 pair, at most2 higher, and hp>=ht, take threshold hp+ht.
def run(label,np,nt,k,common=False):
 best=None
 for hp,pr in E.items()if np or common else [(0,0)]:
  for ht,tr in T.items()if nt else [(0,0)]:
   if common and hp<ht:continue
   h=F(np*hp+nt*ht,1000)
   if h>=1:continue
   gamma=1/(1-h);a=[ceil(gamma*(pr+tr))]*80;tail=0
   for q,c,vs in R['prefix']:
    f=max(gamma,1/(1-F(c*k,100*q)))
    for i,v in enumerate(vs):a[i]+=ceil(f*v)
   for q,c,v in R['suffix']+[[65537,150,R['tail']]]:tail+=ceil(v*max(gamma,1/(1-F(c*k,100*q))))
   gap=M-max(a)-tail;v=(gap,hp,ht,a.index(max(a)),gamma,pr,tr)
   if best is None or v>best:best=v
 print(label,np,nt,k,'best',best,'density',int(best[0]/C)if best[0]>0 else 0)
for np,nt in [(3,1),(3,0),(2,1),(1,2),(0,3)]:
 for k in range(5):run('rank counts',np,nt,k)
for k in [3,4,5]:run('common at most two supports and at most one pair',1,1,k,True)
