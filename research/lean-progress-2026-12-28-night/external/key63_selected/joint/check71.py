"""Exact certificate extension for EP273_R5_UA/package. See Joint71.md."""
from pathlib import Path
import sys,json,gzip,ast
import numpy as np
from math import prod,gcd,ceil
from fractions import Fraction as F
if not __debug__:raise RuntimeError('Enable asserts')
base=Path(__file__).resolve().parent
root=Path(sys.argv[1]).resolve() if len(sys.argv)>1 else base
sys.path.insert(0,str(root))
from paired import mc,s,u,packed
from high48 import weights48
U=10**15
T=10**7
def parse(t):
 if t.startswith('local/'):return ast.literal_eval(t[6:]),100,3
 c,t,d,f,r,k,v,r42=ast.literal_eval(t[3:])
 side=[(4,0),(6,1),(12,3),(10,0),(16,2),(18,5),(36,17 if c==5 else c)]
 if t>=0:side.append((30,t))
 if d>=0:side.append((60,14 if d==2 and t==2 else d))
 if f and (f,r)!=(28,3):side.append((f,r))
 if r42>=0:side.append((42,r42))
 return side,k,v
raw=json.loads((root/'paired.json').read_text())
src=[parse(t)for t,_,_ in raw]
m0=[int(F(x.split(' after29')[0].split()[-1])*U)for x in (root/'checked.log').read_text().splitlines()if ' after29 ' in x]
assert len(src)==len(m0)==80 and u.C==[200,205,209,196,234,235]
def before():
 if '--rebuild' in sys.argv:
  profiles={B:[s.cond(r,B,k,v)for r,k,v in src] for B in (2,6)}
  cs=[]
  for j in (0,2,4):
   work=[packed(j,j+1,(1<<j)-1,root/f'a{j}.npy',profiles,name+str(j),[2,6],cut,lim)for name,cut,lim in [('old',180,150000),('rich',600,4000000)]]
   cs.append(np.concatenate(work,axis=1))
  assert np.array_equal(np.concatenate(cs).min(1),np.load(base/'oldcost.npy'))
 old=np.load(base/'oldcost.npy')
 assert old.shape==(6,80) and old.dtype==np.int64 and np.array_equal(m0-old.sum(0),[v for t,h,v in raw])
 return old
def charge(st,profile,data):
 B,cut,lim,axis,plans=data
 assert B==6 and len(plans)==B
 E,n,support,amp,c,weights,denom,tail=st
 K=256*u.L
 ok=(n%3==0)&(amp>(c-120)*K//c)
 y=n[ok]//3; keep=n[ok]<=lim; t=n[ok][keep]
 code=np.zeros(len(y),'i8')
 for p,H in [(2,16),(3,9),(5,5),(7,7)]:
  m=1;v=H//gcd(H,B)
  while v>1:v//=p;m+=1
  code=code*m+sum(y%p**j==0 for j in range(1,m))
 W,Hden=profile
 W=W[:,axis,:][:,code]
 w=weights[ok].astype(object)
 rem=amp[ok].astype(object)*c-(c-120)*K
 assert rem.min()>0
 gs=np.gcd(2*n,B)
 I=np.flatnonzero((n<=cut)&(support>K//50000))
 D=n[I];g=gs[I];X=support[I].astype(object)*c
 pay=rem*0
 cost=0
 for z in (6,2):
  sm=np.zeros_like(support);sm[I[g==z]]=support[I[g==z]]
  a=np.minimum(rem,u.zeta(np.where(gs==z,support,0),E)[ok].astype(object)*c);rem-=a
  use=np.minimum(a,u.zeta(sm,E)[ok].astype(object)*c);use[~keep]=0
  cost+=int((w*(a-use))@W.reshape(B//z,z,-1).sum(0).max(0))
  pay+=use
 assert not rem.any()
 pay=pay[keep]
 irs=[np.flatnonzero(t%d==0)for d in D]
 val=np.zeros((len(D),B),object)
 for b,row in enumerate(plans):
  assert sum(x for x,o in row)==T
  Q=w[keep]*W[b,keep]
  for x,o in row:
   assert type(x)==int and x>=0 and sorted(o)==list(range(len(I)))
   left=pay.copy()
   for h in o:
    ir=irs[h]
    amt=np.minimum(left[ir],X[h]);left[ir]-=amt
    val[h,b%g[h]]+=int(Q[ir]@amt)*x if len(ir) else 0
   assert not left.any()
 total=cost*T+sum(map(int,val.max(1)))
 return ceil(F(total*U,int(denom)*Hden*T))+ceil(3*tail*U)
old=before()
loss=old.copy()
block=s.Block(0,0,1)
a=np.load(root/'a0.npy')
assert a.shape==block.d.shape and a.dtype==np.int64 and 0<=a.min() and a.max()<=256
stages=[s.stage(block,A,a,h)for h,A in enumerate(block.labels)]
for h,J,data in json.loads(gzip.decompress((base/'plans71.json.gz').read_bytes())):
 for i in J:
  rows,k,v=src[i]
  val=charge(stages[h],s.cond(rows,6,k,v),data)
  loss[h,i]=min(old[h,i],val)
  print('prime',u.P[h],'row',i,'saving',old[h,i]-loss[h,i],flush=True)
fees=[x-sum(map(int,loss[:,i])) for i,x in enumerate(m0)]
seen=[]
for line in (root/'fast.log').read_text().splitlines():
 if line.startswith('increase '):
  i,x,y,g,v=map(int,line.split()[1:])
  assert x==m0[i] and g==y-x and v==raw[i][2]+g
  fees[i]+=g
  seen.append(i)
assert seen==[53,58,59,65,66,70,72,73,74,77,78,79]
W=[weights48(*row) for row in src]
rows,k,v=src[8]
assert rows==[(4,0),(6,1),(12,3),(10,0),(16,2)]
even=[weights48(rows+[(18,r),(36,l)],k,v) for r in range(0,18,2) for l in range(2,36,4) if l%18!=r]
P=[2,3,5,7,11,13,17,19,23,29]
caps=[120]*4+[200,205,209,196,234,235]
d=prod(F(c,120)for c in caps)
moment=F(1,2)*prod(1+F(c,120*(p-1))for p,c in zip(P,caps))
lines=[list(map(int,line.split()))for line in (root/'compact48.log').read_text().splitlines()]
assert [x[0] for x in lines]==[31,37,41,43,47,53,59,61,67,71]
assert [x[2] for x in lines]==[224,240,249,263,274,294,314,340,358,376]
for p,n,c,v,*a in lines:
 assert len(a)==48 and min(a)>=0 and sum(a)*115200<2**63 and moment>=F(v,10**18)
 err=ceil((moment-F(v,10**18))*F(c*U,120*(p-1)))
 prices=[int(min(w@a)) for w in W]
 prices[8]=max(int(min(w@a)) for w in even)
 fees=[f-ceil(F(y,115200))-err for f,y in zip(fees,prices)]
 d*=F(c,120)
 moment*=1+F(c,120*(p-1))
 print('stage',p,'min',min(fees),'row',fees.index(min(fees)),'ordinary',int(min(fees)/d),flush=True)
 if p==67:assert int(min(fees)/d)>=25598342
print('smallest',sorted((f,i) for i,f in enumerate(fees))[:8])
assert min(fees)>=77353105832 and int(min(fees)/d)>=379940
