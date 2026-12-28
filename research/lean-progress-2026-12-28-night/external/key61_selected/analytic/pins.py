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
  t=2**k-(1+k if s==1 else 1)
  if t<=0:return 0
  u=2**(k+s)-y if allpairs else t
  assert u>=t
  a=c*y;b=(q-1)*(c-100)
  return up(t*(f(a+c*u,b)-f(a,b)),u)+c*t*need
 return price
def run():
 price=heights()
 d=[V]+[0]*J
 tot=[0,0];mx=[0,0]
 def cost(q,c,w,scale):
  for mode in [0,1]:
   if q>=37:
    v=sum(y*price(q,c,k,1,mode) for k,y in enumerate(w))
    mx[mode]=max(mx[mode],up(v*L,V**2*100*(q-1)))
   if q>37:
    v=sum(y*price(q,c,k,2,mode) for k,y in enumerate(w))
    tot[mode]+=up(v*scale*L,V**3*100*(q-1))
 for q in ps:
  if q<31:continue
  c=cap(q)
  cost(q,c,d,V)
  D=[];R=0
  for v in d:
   D.append(up(v*(100*q-c)+c*R,100*q))
   R=up(R+v*(q-1),q)
  d=D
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
 assert mx==[2943137637699,2960587027380] and tot==[906024900274113,1114886260736266]
 for mode in [0,1]:
  d=mx[mode]+hi;t=tot[mode]+hi
  val=ceil(F(165,3100)*(d+F(165,3700)*t))
  assert val<base-far
  print('mode',mode,'max',mx[mode],'sum',tot[mode],'d',d,'t',t,'debit',val,'margin',base-far-val)
  if mode==1:
   for p in (31,37,41,43,47,53,59,61,67,71,97,127,503,1021):
    v=F(cap(p),100*p)
    w=max(F(cap(r),100*r) for r in ps if r>p)
    a=ceil(v*(d+w*t))
    print('floor',p,'max_price',a,'min_pairs',ceil(F(base-far,a)))
run()
