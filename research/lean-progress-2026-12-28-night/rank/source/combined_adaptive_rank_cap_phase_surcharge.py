#!/usr/bin/env python3
"""Exact row-coherent rank surcharge, common positive hinge aggregation.
Each state chooses fixed hinge or linear Y by previous normalized top-M
upper; retain true activation index plus upward slope/downward intercept.
Every integer positive hinge's rounding error is nondecreasing after its
true activation index, so raising at H0 by subtracting the SAME evaluation
is a valid upper on the true raised hinge. Constants charged actual M,
row profile weighting only on represented raised terms.
"""
import sys,json,gzip
from pathlib import Path
from fractions import Fraction as F
from math import ceil
root=Path(sys.argv[1]).resolve();evidence=Path(sys.argv[2]).resolve();baseline=Path(sys.argv[3]).resolve();K=int(sys.argv[4])if len(sys.argv)>4 else 5;cut=251;target=int(sys.argv[5])if len(sys.argv)>5 else 0
mat=json.loads(gzip.decompress((Path(__import__('os').environ.get('PAIR_PHASE_MATRIX',str(evidence/'pure_matrix_rank_joint_row8_phases.json.gz')))).read_bytes()));mass=mat['masses'];rows=mat['profiles'];assert len(rows)==len(mass)==151
base=list(map(int,next(l.split()[3:]for l in baseline.read_text().splitlines()if l.startswith('base row totals '))));assert len(base)==len(rows)
sys.argv=sys.argv[:1];sys.path.insert(0,str(root));from rank import *
assert M==mat['M'];Q=10**30;HH=len(w)-1;H0=17;H1=H0*M*(U//L)+s[H0+1]-H0*w[H0+1]+delta*(U//L)
plans=[(K,r)for r in ([target]if target else [7,8,9,10])];models=[specs(*pair)for pair in plans]
class Agg:
 def __init__(self):self.sl=[0]*(HH+2);self.it=self.sl.copy();self.miss=0
 def add(self,m,n,a,b,p,u,r):
  if not m or not u:return
  den=S*b*p;fac=m*n*Q;sc=up(fac*u,den);it=fac*r//den
  self.miss+=sc
  k=r//u+1 # only true positive states, so error monotonic above activation
  if k<=HH:self.sl[k]+=sc;self.it[k]+=it
 def stage(self,law,miss,q,n,a,b,states):
  p=q-1;floor=(a-b)*p
  self.add(miss,n,a,b,p,a,0)
  for i,(t,j)in states.items():
   m=law[i]
   if not m:continue
   r=max(0,floor-a*j);u=a*t;c=max(0,u*H0-r);k=max(r,u*H0);h=min(HH,1+k//u)
   vv=c*M*(U//L)+u*(s[h]+delta*(U//L))-w[h]*k;assert vv>=0
   if a*(t-1)*H1<vv:u=a*(t-1);r=0
   self.add(m,n,a,b,p,u,r)
 def profile(self):
  cumsl=cumit=0;out=[]
  for h in range(HH+1):
   cumsl+=self.sl[h];cumit+=self.it[h];z=h*cumsl-cumit;assert z>=0 and (not out or z>=out[-1]);out.append(z)
  return out,up(self.miss*delta,Q)
law=dict.fromkeys(pairs,0);law[0,0]=total=S;miss=0;A=[Agg()for _ in plans];coef=[F(1)]+[F(0)]*10;penalty=[F(0)]*len(plans)
for q,n,a,b in group():
 if q<=cut:
  for i,(_,r)in enumerate(plans):penalty[i]+=M*F(a-b,b)*coef[r-1]
  v=F(a,b*q)
  for j in range(10,0,-1):coef[j]+=v*coef[j-1]
 if q>=65537:law,total,miss=evolve(law,total,q,n,a,b)
 for o,h in zip(A,models):o.stage(law,miss,q,n,a,b,h)
 if q<=65536:law,total,miss=evolve(law,total,q,n,a,b)
# independently check cell counts reproduce full histogram from external package
hist=[[0]*(HH+1)for _ in range(24)]
for l in open(evidence/'H_cell.log'):
 if l.startswith('b '):_,i,h,v=l.split();hist[int(i)][int(h)]=int(v)
for h in range(1,HH):assert sum(b[h]for b in hist)==w[h]-w[h+1]
# Optional exact additional-wheel replacement of SAME represented weights.
extra=__import__('os').environ.get('PAIR_EXTRA_WHEEL')
if extra:
 for line in Path(extra).read_text().splitlines():
  if line.startswith('r '):
   _,b,h,k,w0=line.split();b,h,k,w0=map(int,(b,h,k,w0));assert 0<=k<=h and hist[b][h]>=w0
   hist[b][h]-=w0;hist[b][k]+=w0
WT=[]
for H in hist:
 cc=[0]*(HH+2)
 for h in range(HH,-1,-1):cc[h]=cc[h+1]+H[h]
 WT.append(cc)
unit=sorted([F(a,b*q)for q,n,a,b in group()if q<65536],reverse=True);unit=unit[0]*unit[1];tail=8453175642;large=17660877450
for (k,r),ag,pen in zip(plans,A,penalty):
 G,missing=ag.profile();GT=[]
 for H in hist:
  cc=[0]*(HH+2)
  for h in range(HH,-1,-1):cc[h]=cc[h+1]+H[h]*G[h]
  GT.append(cc)
 # choose exact quantile H0 by monotonicity for each orientation. The true
 # minimum of raised cost is achieved where represented tail mass crosses M.
 # Missing measure handled by full first moment independent of this choice.
 costs=[];quant=[];winners=[]
 for i,(_,prof,_) in enumerate(rows):
  vals=[]
  for W in prof:
   lo=0;hi=HH
   thresh=192*mass[i]*(U//L)
   while lo<hi:
    h=(lo+hi)//2;t=sum(int(W[b])*WT[b][h+1]for b in range(24))
    if t<=thresh:hi=h
    else:lo=h+1
   h=lo;v=sum(int(W[b])*(GT[b][h+1]-G[h]*WT[b][h+1])for b in range(24));assert v>=0
   cost=up(M*G[h],Q)+up(v*M,192*mass[i]*Q*(U//L))+missing;vals.append((cost,h,len(vals)))
  v,h,o=min(vals);costs.append(v);quant.append(h);winners.append(o)
 total=[b+c+tail+large+ceil(pen)for b,c in zip(base,costs)];z=max(total);rem=M-z
 if rem>0:t=ceil(F(rem,M)/unit)-1;density=int((rem-M*t*unit)/(C*(1-t*unit)))
 else:t=-1;density=0
 print('rank',r,'row',total.index(z),'max extra',max(costs),'coherent total',z,'reserve',rem,'D'+str(K),t+1,'density',density,'H0 worst',quant[total.index(z)],'missing',missing,flush=True)
 print('row extras',*costs,flush=True)
 if r==8:
  i=total.index(z);h0=quant[i];W=rows[i][1][winners[i]];arr=[]
  for a,b0 in zip([0,16,32,64,128,256,512,1024,2048,4096],[16,32,64,128,256,512,1024,2048,4096,HH+1]):
   wv=sum(int(W[b])*sum(hist[b][h]*max(0,G[h]-G[h0])for h in range(a,min(b0,HH+1)))for b in range(24))
   arr.append(up(wv*M,192*mass[i]*Q*(U//L)))
  print('row8 raised histogram contributions Hbins',arr,flush=True)
