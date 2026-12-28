"""Existence/failure debit on the actual all-exceptional pivot block."""
from fractions import Fraction as F
from pathlib import Path
from math import ceil
import json
O=Path(__file__).resolve().parent;S=O.parent/'fast_latest'
r=json.loads((S/'rowwise_pure_receipt.json').read_text());M=r['M'];C=F(r['C'])
E={}
for line in (S/'orders.log').read_text().splitlines():
 if line.startswith('n '):
  a=line.split();E[int(a[1])]=int(a[a.index('cost')+1])
assert E[10]==1154769726498 and len(E)==7
rows=r['prefix']+[[q,c,[v]*80]for q,c,v in r['suffix']]+[[65537,150,[r['tail']]*80]]
for m in [1,2,3,4]:
 n=2**m-m-1
 for k in range(0,9):
  best=None
  for h,cost in E.items()if n else [(0,0)]:
   if h*n>=100:continue
   gamma=F(100,100-h*n)
   arr=[0]*80;tail=0
   for q,c,vs in rows:
    z=F(c*k,100*q);assert z<1
    f=max(gamma,1/(1-z))
    if q>251:tail+=ceil(f*vs[0]);continue
    for i,v in enumerate(vs):arr[i]+=ceil(f*v)
   phi=max(arr)+tail;extra=ceil(gamma*cost);gap=M-phi-extra
   a=(gap,h,gamma,phi,extra)
   if best is None or a>best:best=a
  if best is None:continue
  g,h,gamma,ph,ex=best
  print('m',m,'k',k,'threshold per support',F(h,100),'gamma',gamma,'pure debit',ph,'excess debit',ex,'reserve',g,'density',int(g/C)if g>0 else 0)
