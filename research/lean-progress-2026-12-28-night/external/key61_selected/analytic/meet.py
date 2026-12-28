from surcharge import *
from end import np,B1
import hashlib
from pathlib import Path
# V=10^24, L=10^15
assert V==10**24 and J==28 and L==10**15
def heights():
 assert hashlib.sha256(Path("outside.bin").read_bytes()).hexdigest()=="677bd0676c6c95067488dd2e66a2f01c9f5d702a0af6e5ae5440629588ede517"
 ww=[int(t*V)for t in weights()]
 r=[0]*65537;l=0
 def items(seq):
  nonlocal l
  for n,h,t,j in seq:
   assert 0<h<=t and h<65536
   z=ww[j]//n
   r[h]+=z;l+=z*t
 items(zip(x.tolist(),H.tolist(),tau.tolist(),M.tolist()))
 a=np.fromfile('outside.bin',dtype=[('n','<u8'),('h','<u4'),('t','<u4'),('j','<u4')])
 for i in range(0,len(a),40000):items(a[i:i+40000].tolist())
 need=ceil(B1*V)-l
 assert 0<=need<2*10**18
 R=[0]*len(r);T=[0]*len(r)
 for j in range(len(r)-2,-1,-1):R[j]=R[j+1]+r[j];T[j]=T[j+1]+j*r[j]
 print('extra',need,'h',max(i for i,v in enumerate(r) if v),'sum',T[0],flush=True)
 def f(a,b):
  j=min(len(R)-1,b//a+1)
  return a*T[j]-b*R[j]
 def price(q,c,k,s,allpairs):
  y=1+(k+s)*(k+s+1)//2
  t=tailcount[s,allpairs,k]
  if t<=0:return 0
  u=2**(k+s)-y
  assert u>=t
  a=c*y;b=(q-1)*(c-100)
  return up(t*(f(a+c*u,b)-f(a,b)),u)+c*t*need
 return price
cases=[(s,m)for m in range(4,7) for s in [1,2,3,4]]+[(0,m)for m in range(7,10)]
tailcount={(s,m,k):2**k-sum(math.comb(k,i)for i in range(m-1-s))for s,m in cases for k in range(J+1)}
def run():
 price=heights()
 d=[V]+[0]*J
 tot={};mx={}
 def cost(q,c,w,scale):
  for s,m in cases:
   if q<=ps[9+s]:continue
   v=sum(y*price(q,c,k,s,m)for k,y in enumerate(w) if y)
   mx[s,m]=max(mx.get((s,m),0),up(v*L,V**2*100*(q-1)))
   tot[s,m]=tot.get((s,m),0)+up(v*scale*L,V**3*100*(q-1))
 i=10
 while i<len(ps):
  q=ps[i];c=cap(q);scale=0
  while i<len(ps) and cap(ps[i])==c and ps[i]<=q+q//50:
   p=ps[i];i+=1
   scale+=up((q-1)*V,p-1)
   D=[];R=0
   for v in d:
    D.append(up(v*(100*p-c)+c*R,100*p))
    R=up(R+v*(p-1),p)
   d=D
  cost(q,c,d,scale)
 for ell,S,Mom,*law in blocks:
  a=conv(d,law);r=1<<(ell-1)
  cost(r+1,150,a,r*S)
 assert sum(up(cap(q)*V,100*(q-1)) for q in ps if q>=31)+up(150*B,100)<3*V
 hi=ceil(B1*3*G*L/(V*4**(J+1)))
 far=tail(tables()[-1])
 print('high',hi,'far',far)
 rows=list(csv.DictReader(open("improved.csv")))
 assert len(rows)==80
 assert hi==1719896 and far==83849772386
 base=min(int(row['balance'])for row in rows)
 assert base==7480318718637
 print('base',base,'remaining',base-far)
 for s,m in cases:print(s,m,mx[s,m]+hi,tot[s,m]+hi)
run()
