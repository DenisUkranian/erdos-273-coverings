"""Exact certificate for all exterior subsystems on at most three primes."""
from improved import improve
import os,sys,io,contextlib
from pathlib import Path
from fractions import Fraction as F
from math import prod,ceil,factorial
from itertools import combinations,product
assert __debug__ and len(sys.argv)==1
os.chdir(Path(__file__).resolve().parent)
sys.path.insert(0, str(Path('package').resolve()))
from proof import increase, calc, phaseprices, fees, matrix, data, M, C, delta, ps, tail, V, up, L
assert M == 22775667648587 and C == F(256547291,8294400)
knots=[100,108,116,124]
coeff=[15741,81579,1534,8161]
B=F(99208,100000)
T=F(124,100)
h=F(8,100)
j3=F(16,1000)
def plus(x):return max(x,0)
def g(y):return sum(F(c,100000)*plus(F(k,100)-y) for k,c in zip(knots,coeff))
def local():
 grid=[F(0)]+[F(k,100) for k in knots]
 assert all(c>0 for c in coeff) and g(0)>1
 val=[]
 for b,c in product(grid,repeat=2):
  pts=grid[:]
  if b*c>h:
   r=(h*(b+c)+j3)/(b*c-h)
   if 0<r<T:pts.append(r)
  for a in pts:
   val.append(g(a)+g(b)+g(c)+B*plus(a*b*c-h*(a+b+c)-j3))
 print("Local cases",len(val),"minimum",min(val),float(min(val)),flush=True)
 assert min(val)>=1
def pure_cost():
 with contextlib.redirect_stdout(io.StringIO()):
  masses=improve(increase())
  tab=calc(phaseprices())
 assert len(masses)==80 and min(masses)>=M
 bills=[[0]*len(masses) for t in knots]
 for q in ps:
  if q<31:continue
  if q>65536:break
  c=data[q][0] if q<=1531 else 160
  if q<=251: mat=matrix(q,c,tab,masses)
  else: f=fees(q,c,tab)
  for l,t in enumerate(knots):
   j,d=divmod((t-100)*(q-1),c)
   assert j+1<=q-1
   def chord(a,b):return up((c-d)*a+d*b,c)+up(c*delta,100*(q-1))
   if q<=251:vec=[chord(y[j],y[j+1]) for y in mat]
   else:vec=[chord(f(j),f(j+1))]*80
   bills[l]=[a+b for a,b in zip(bills[l],vec)]
 assert F(4,27)*F(3,2)**3/F(26,100)**2<8
 extra=4*tail([V]*3,M,0)
 rows=[up(sum(k*(a+extra) for k,a in zip(coeff,y)),100000) for y in zip(*bills)]
 print('Pure envelopes', [max(x)+extra for x in bills], 'weighted',max(rows),'row',rows.index(max(rows)),flush=True)
 return max(rows)
def mixed_cost():
 os.chdir('package')
 with contextlib.redirect_stdout(io.StringIO()):
  import full as z
 os.chdir(Path(__file__).resolve().parent)
 assert z.charges[8]==1684312963804
 H=z.H
 assert max(H)==13466
 pair=z.charges[8]-sum(z.prices(v,8,z.big) for S,v in z.catalog if len(S)>=3)
 # Remove only the unused non-pair grid terms.
 # The whole missing-moment charge is retained.
 assert all(z.cap(q)==c for q,(c,_) in data.items())
 assert z.r[:2]==[F(212,3000),F(218,3600)]
 assert F(150,100*65535)*z.r[0]*z.r[1]*max(H)<j3
 def triples():
  for i,x in enumerate(z.r):
   if x**3*max(H)<=j3: break
   for j in range(i+1,len(z.r)):
    v=x*z.r[j]
    if v*z.r[j]*max(H)<=j3:break
    for k in range(j+1,len(z.r)):
     a=v*z.r[k]
     if a*max(H)<=j3:break
     yield a
 grid=sum(z.prices(v,F(8,5),z.big) for v in triples())
 W=10**38; e=[W,0,0,0]
 for v in z.r:
  for i in (3,2,1): e[i]+=ceil(v*v*e[i-1])
 rest=F(9,4*65535)
 elem=sum(F(e[3-i],W)*rest**i/factorial(i) for i in range(4))
 missing=ceil(L*z.miss*elem/(4*j3))
 assert z.miss>0 and z.miss<F(1,5)
 want={t for t in combinations([p for p in ps if 31<=p<=180000//(31*37)],3) if prod(t)<=180000}
 seen=set(); saving=0
 for row in Path('triple.log').read_text().splitlines():
  if row.startswith('moments'):
   assert row == Path('package/special.log').read_text().splitlines()[0]
   continue
  kind,p,q,r,c,*v=row.split()
  triple=tuple(map(int,(p,q,r)))
  assert kind=='t' and triple in want and triple not in seen
  assert prod(z.cap(k) for k in triple)==int(c)
  assert len(v)==5 and int(v[3])>=0
  saving+=int(v[3]);seen.add(triple)
 assert want==seen and len(seen)==230
 tri=grid+missing-saving
 assert tri>0
 print('Pair',pair,'triple grid',grid,'missing',missing,'saving',saving,'net',tri,flush=True)
 return ceil(B*(T*pair+tri))
if __name__=='__main__':
 local()
 mixed=mixed_cost()
 pure=pure_cost()
 gap=M-mixed-pure
 print("M",M,"pure",pure,"mixed",mixed,"gap",gap,"density floor",int(gap/C))
 assert gap>0
 print("PASS")
