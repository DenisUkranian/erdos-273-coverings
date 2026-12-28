"""Variable rank cutoffs. Integer lower laws and upper charges."""
import sys,os
from pathlib import Path
from math import ceil,comb
from fractions import Fraction as F
here=Path(__file__).resolve().parent
os.chdir(here)
sys.path.insert(0,str(here/'package'))
from external import getdata,ps,L,U,C,up
assert __debug__ and len(sys.argv)==1
M=22775667648587
data,w,s,delta=getdata('package/multi.log')
shifts=dict(tuple(map(int,r.split())) for r in open('package/shifts.txt'))
assert list(shifts)==[p for p in ps if 31<=p<65536]
def group():
 for q,j in shifts.items():
  c=data[q][0] if q<=1531 else 160
  a,b=c*(q-1),100*(q-1)+j*c
  assert a>b and j>=0 and a<3*b
  yield q,1,a,b
 end=65536
 from bisect import bisect_right
 for k in range(16,20):
  for j in range(16,32):
   hi=(j+1)*2**(k-4)
   n=bisect_right(ps,hi)-bisect_right(ps,end)
   yield end+1,n,3,2
   end=hi
 for row in open('PrimeCounts.tsv'):
  j,i,q,hi,n,v=map(int,row.split())
  if j==29:break
  assert q==end+1 and hi==end+2**(j-4)
  yield q,n,3,2
  end=hi
 assert end==2**29
D=26
E=10
S=10**38
pairs=[(d,e) for d in range(D+1) for e in range(E+1) if d>0 or e==0]
pow2={(d,e):1<<(d+e) for d,e in pairs}
def power(x,n,upward):
 v=S
 while n:
  if n%2:v=(v*x+(S-1)*upward)//S
  n//=2
  if n:x=(x*x+(S-1)*upward)//S
 return v
def evolve(law,total,q,n,a,b):
 total=up(total*power(S+up(S*a,b*(q-2)),n,True),S)
 if n==1:
  for d in range(D,0,-1):
   tmp=0
   for e in range(E+1):
    tmp=law.get((d-1,e),0)+tmp//q
    law[d,e]=((b*q-a)*q*law[d,e]+a*(q-1)*tmp)//(b*q*q)
  law[0,0]=law[0,0]*(b*q-a)//(b*q)
 else:
  mass=power(S-up(S*a,b*q),n,False)
  terms=[(0,0,mass)]
  for j in range(1,min(n,D)+1):
   mass=mass*(n+1-j)*a*(q-1)//(j*(b*q-a)*q)
   if not mass:break
   for t in range(E+1):
    v=mass*comb(j+t-1,t)//q**t
    if v:terms.append((j,t,v))
  law={(d,e):sum(v*law.get((d-j,e-t),0) for j,t,v in terms if d>=j and e>=t)//S for d,e in pairs}
 miss=total-sum(z*pow2[i] for i,z in law.items())
 assert miss>=0
 return law,total,miss
def poly(d,e):
 p=[1]
 for i in range(d):
  z=1+(i+e)//d
  p=[a+z*b for a,b in zip(p+[0],[0]+p)]
 assert sum(p)<=pow2[d,e]
 return p
def specs(k,r):
 out={}
 for d,e in pairs:
  if d<r-1:continue
  g=poly(d,e)
  out[d,e]=1+sum(g[r-1:]),k*sum(g[1:r-1])
 return out
def price(law,miss,q,n,a,b,states):
 den=b*(q-1)
 floor=(a-b)*(q-1)
 bill=miss*a*(s[1]+delta*(U//L))
 for i,(t,j) in states.items():
  m=law[i]
  if not m:continue
  r=max(0,floor-a*j)
  u=a*t
  h=min(len(s)-1,1+r//u)
  bill+=m*(u*(s[h]+delta*(U//L))-w[h]*r)
 return up(n*bill,S*den*(U//L))
def calc():
 plans=[(0,7),(0,8),(4,9),(5,10),(5,11),(5,12)]
 models=[specs(*pair) for pair in plans]
 direct=specs(0,2)
 law=dict.fromkeys(pairs,0)
 law[0,0]=total=S
 miss=0
 costs=[0]*len(plans)
 full=0
 snapshots={}
 unit=sorted([F(a,b*q) for q,n,a,b in group() if q<65536],reverse=True)
 assert unit[1]>F(3,2*65536)
 unit=unit[0]*unit[1]
 print('unit',unit,'delta',delta,flush=True)
 for q,n,a,b in group():
  if q>=65537:
   if (q-1)&(q-2)==0:snapshots[(q-1).bit_length()-1]=(costs.copy(),full)
   law,total,miss=evolve(law,total,q,n,a,b)
   full+=price(law,miss,q,n,a,b,direct)
  for j,h in enumerate(models):costs[j]+=price(law,miss,q,n,a,b,h)
  if q<=65536:law,total,miss=evolve(law,total,q,n,a,b)
 snapshots[29]=(costs.copy(),full)
 print('bounds',costs,'direct',full,'moment upper',up(total,S),'missing in L',up(miss*L,S),flush=True)
 base={int(v[0]):int(v[-1]) for v in (line.split() for line in open('low.log'))}
 assert base=={0:5878381602793,4:2720779839884,5:639845869943}
 z=next(l.split() for l in open('finite_core.log') if l.startswith('k L s e 29 287 '))
 assert z[10]=='tail' and z[12]=='large'
 tail,large=map(int,[z[11],z[13]])
 assert tail==8453175642 and large==17660877450
 for i,(k,r) in enumerate(plans):
  for l,(x,f) in snapshots.items():
   rem=base[k]-x[i]-(full-f)-tail-large
   if rem<=0:continue
   t=ceil(F(rem,M)/unit)-1
   density=int((rem-M*t*unit)/(C*(1-t*unit)))
   assert t>=0 and density>0
   print('k',k,'r',r,'l',l,'high',x[i],'all',full-f,'gap',rem,'D',t+1,'density',density)
if __name__=='__main__':calc()

