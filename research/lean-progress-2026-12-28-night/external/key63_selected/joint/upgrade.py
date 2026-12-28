"""Read check71.py from previous supplement, reproduce it, then extend over prime 73."""
from pathlib import Path
import sys,json,gzip,runpy
here=Path(__file__).resolve().parent
prev=here if (here/'check71.py').exists() else here.parent.parent/'final'
ns=runpy.run_path(str(prev/'check71.py'))
for name in 'old loss fees m0 raw root src W even U s u np ceil F lines charge moment d'.split():globals()[name]=ns[name]
assert __debug__
def upgrade():
 plans=json.loads(gzip.decompress((here/'upgrade.json.gz').read_bytes()))
 for h,k,J,data in plans:
  j=h-h%2
  block=s.Block((1<<j)-1,j,j+1)
  a=np.load(root/f'a{j}.npy')
  assert a.shape==block.d.shape and a.dtype==np.int64 and 0<=a.min() and a.max()<=256
  st=s.stage(block,block.labels[h-j],a,h-j)
  for i in J:
   r,t,v=src[i]
   val=charge(st,s.cond(r,6,t,v),data)
   delta=max(int(loss[h,i])-val,0)
   fees[i]+=delta
   loss[h,i]-=delta
   print('new',u.P[h],i,delta,flush=True)
upgrade()
print('M71',min(fees),fees.index(min(fees)),int(min(fees)/d))
assert min(fees)==162759241998
assert int(min(fees)/d)==799436
row=list(map(int,(here/'q73.log').read_text().split()))
p,n,c,v,*a=row
assert p==73 and c==394 and 0<=min(a) and sum(a)*115200<2**63
assert moment>=F(v,10**18)
err=ceil((moment-F(v,10**18))*F(c*U,120*(p-1)))
prices=[int(min(w@a)) for w in W]
prices[8]=max(int(min(w@a)) for w in even)
full=np.array([f-ceil(F(y,115200))-err for f,y in zip(fees,prices)],dtype='i8')
den73=d*F(c,120)
print('73 unconditional remainder',int(full.min()),'row',int(full.argmin()))
discount={}
for line in (here/'discount.log').read_text().splitlines():
 q,r,z,m=map(int,line.split())
 assert 0<=r<48 and 0<=m and 0<=z<10000
 discount.setdefault(q,{}).setdefault(r,{})[z]=m
M=180
matrices=[]
for p,n,c,v,*a in lines+[row]:
 hist=discount[p]
 saving=np.zeros((M+1,48),dtype='i8')
 for r in range(48):
  g=hist.get(r,{})
  N=0;Z=0
  for z in range(max(max(g,default=M),M),-1,-1):
   N+=g.get(z,0);Z+=z*g.get(z,0)
   if z<=M and z*c>p*(c-120):
    saving[z,r]=((Z-z*N)*c)//(120*p*1000)
   elif z<=M:saving[z,r]=a[r]
 assert (saving<=a).all()
 left=np.array(a)-saving
 assert left.min()>=0 and left.max()<2**63//115200
 def price(w):
  return (np.min(w@left.T,axis=0)+115199)//115200
 cost=np.array([price(w) for w in W])
 cost[8]=np.max([price(w)for w in even],axis=0)
 oldfee=(np.array([int(min(w@a))for w in W])+115199)//115200
 oldfee[8]=(max(int(min(w@a))for w in even)+115199)//115200
 diff=oldfee[:,None]-cost
 assert (diff>=0).all()
 diff[:,M]=0
 assert (np.diff(diff,axis=1)<=0).all()
 matrices.append((p,diff))
 j=next(k for k in range(M+1) if (full+diff[:,k]).min()<=0)
 zz=(full+diff[:,j-1]).min()
 print('prime',p,'required labels',j,'submass',int(zz),'ordinary',int(F(int(zz),1)/den73))
def combine(which):
 # Maximum decrease in the certified loss which one can guarantee with a total budget.
 t=np.zeros((80,1),dtype='i8')
 for p,table in matrices:
  f=table if which=='labels' else table[:,[(k*p+p-2)//(p-1) if k*p<=(p-1)*M else M for k in range(M+1)]]
  y=np.full((80,t.shape[1]+M),10**17,dtype='i8')
  for k in range(M+1):
   v=y[:,k:k+t.shape[1]]
   np.minimum(v,t+f[:,k,None],out=v)
  t=y
 amounts=full[:,None]+t
 low=amounts.min(0)
 idx=int(np.flatnonzero(low<=0)[0])
 print('total',which,'required',idx,'submass',int(low[idx-1]),'ordinary',int(F(int(low[idx-1]),1)/den73),'row',int(amounts[:,idx-1].argmin()))
 return idx
num=combine('labels')
cnt=combine('divisors')
low=list(map(int,(here/'wmin.txt').read_text().split()))
assert np.array_equal(np.vstack(W+even).min(0),low)
assert int(full.min())==-1539985494242
for typ,cut in (('rare',1000),('choose',10000),('tops',100000)):
 L=[list(map(int,s.split())) for s in (here/(typ+'.log')).read_text().splitlines()]
 assert [r[0] for r in L]==[r[0]for r in lines+[row]]
 assert all(len(r)==25 and min(r)>=0 for r in L)
 lam=[k*10**j for j in range(8) for k in (1,2,5)]
 val=[sum(r[j+1] for r in L) for j in range(24)]
 t=int(full.min())
 n,v,st=max(((u+t-1)//v,v,u)for v,u in zip(lam,val))
 gap=t+st-n*v
 assert gap>0
 print('cut',cut,'sum',st,'price',v,'minimum',n+1,'gap',gap,'density',int(F(gap)/den73))
