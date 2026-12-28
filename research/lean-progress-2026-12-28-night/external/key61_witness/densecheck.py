from fractions import Fraction as F
from math import comb, prod, isqrt, gcd
from itertools import combinations
from collections import defaultdict
from bisect import bisect_right
from functools import lru_cache

a,b=31,37
Z=10**45
S=25;H=5
def ceildiv(x,y):return -(-x//y)
def up(x):return ceildiv(x.numerator*Z,x.denominator)
def makeprimes():
 u=2**24
 s=bytearray(b'\x01')*u
 for p in range(2,isqrt(u)+1):
  if s[p]:s[p*p::p]=bytes(len(s[p*p::p]))
 return [i for i in range(2,u) if s[i]]
def moments():
 d=F(1)
 # Factors for distinct and doubly counted axes.
 V={(0,0):F(1)}
 for p in Q:
  dv=F(p,p-1)
  W=V.copy()
  for (i,j),v in V.items():
   W[i+1,j]=W.get((i+1,j),F(0))+v*dv
   W[i,j+1]=W.get((i,j+1),F(0))+v*dv*dv*F(p+1,p)
  V=W
 B={(i,j):v/(comb(n,i+j)*comb(i+j,i))for (i,j),v in V.items()}
 A=[F(1)]
 for h in range(1,n+1):
  u=F((n-h)*(n-h-1)*w+2*h*(n-h)*g,n*(n-1)*w*prod((n-1-i)*g for i in range(h))) if h<n else F(0)
  v=F(1,M*prod((n-2-i)*g for i in range(h-2))) if h>=2 else F(0)
  A.append(comb(n,h)*max(u,v))
 t=F(a,a-1)*F(b,b-1)
 tp=(1+F(a,a-1))*(1+F(b,b-1))
 direct=up(t*A[2]*B[2,0]+(tp-1)*A[3]*B[3,0]+tp*sum(A[h]*B[h,0] for h in range(4,n+1)))
 mats=[]
 for l in (1,2,3,4,5,n):
  sums=[F(0)]*4;ss=[[F(0)]*4 for _ in range(4)]
  for i in range(1,l+1):
   sums[min(i,3)]+=A[i]*B[i,0]
   for j in range(1,l+1):
    for m in range(max(0,i+j-n),min(i,j)+1):
     r=i+j-m
     ss[min(i,3)][min(j,3)]+=A[r]*comb(r,i)*comb(i,m)*B[i+j-2*m,m]
  mats.append(([up(v)for v in sums],[[up(v)for v in row]for row in ss]))
 pin=defaultdict(F)
 for h in range(1,H+1):
  for j in range(1,H+1):
   pin[min(h,j),max(h,j)]+=F((a-1)*(b-1),a**h*b**j)
 tail=up(tp-sum((1+h)*(1+j)*v for (h,j),v in pin.items()))
 gross=up(sum(A[h]*B[h,0] for h in range(n+1)))
 rows=[]
 for s in range(S):
  for (h,j),prob in pin.items():
   z=(1+h)*(1+j)*2**s
   x=[z-1-h-j-s-h*j-(h+j)*s-comb(s,2),z-1-h-j-s,z-1,z]
   assert min(x)>=0
   mv=[]
   for vec,mat in mats:
    mu=sum(v*w for v,w in zip(vec,x))
    var=sum(mat[r][t]*x[r]*x[t] for r in range(1,4)for t in range(1,4))
    mv.append((mu,var))
   rows.append((s,up(prob),x[0],mv))
 return direct,rows,up(tp),tail,gross
def conv(X,Y):
 return [ceildiv(sum(X[i]*Y[j-i] for i in range(j+1)),Z)for j in range(S)]
def account(P):
 R=[p for p in P if p>=31 and p not in Q and p not in (a,b)]
 i=0;prob=[Z]+[0]*(S-1);m2=m8=Z
 while i<len(R):
  p=R[i];j=i+1 if p<3000 else bisect_right(R,p*201//200)
  c=119 if p<257 else 135 if p<3000 else 150
  count=j-i
  e=[up(1-F(c,100*p))]+[up(F(c*(p-1),100*p**(t+1)))for t in range(1,S)]
  v=count-1;z=e
  while v:
   if v&1:prob=conv(prob,z)
   v//=2
   if v:z=conv(z,z)
  def grow(m,r):
   y=up(1+F(c*(r-1),100*(p-r)))
   v=count
   while v:
    if v&1:m=ceildiv(m*y,Z)
    y=ceildiv(y*y,Z);v//=2
   return m
  m2=grow(m2,2);m8=grow(m8,8)
  yield p,c,count,prob,m2,m8
  prob=conv(prob,e);i=j
def check(P):
 direct,rows,tp,tail,gross=moments()
 losses=[0,direct,2*direct,3*direct]
 for p,c,count,prob,m2,m8 in account(P):
  err=ceildiv(gross*(tail*m2+ceildiv(tp*m8,4**S)),Z**2)
  for k in [3]:
   val=0
   for s,ph,x,mv in rows:
    t=((p-1)*(c-100)*Z)//c-k*x*Z
    cost=k*mv[-1][0]+max(0,-t)
    if t>0:
     base=cost
     for mu,var in mv:
      mu*=k;var*=k*k
      if var*Z>=2*t*mu:
       stop=(mu-t+isqrt(t*t+var*Z-2*t*mu)+2)//2
      else:
       stop=ceildiv(var*Z,4*t)
      cost=min(cost,base-mu+stop+3*k*(s+1)*36*2**s)
    val+=prob[s]*ph*cost
   losses[k]+=ceildiv((k*err+ceildiv(val,Z**2))*c*count,100*(p-1))
 for k in [3]:
  L=losses[k]
  e=ceildiv((Z-L)*M,Z)
  assert ceildiv(L*10**9,Z)<=590358471
  print("Upper auxiliary loss per 1e9",ceildiv(L*10**9,Z))
  assert sum(F(3,2*p) for p in P if 257<p<=7000)<F(3,4)
  rest=(1-F(590358471,10**9)-F(3,514)*F(3,4)**3/6)*M-71
  print("After padding and 71 replacements, E3 >=",ceildiv(rest.numerator,rest.denominator))
  assert rest>400
  
Q=[41,43,47,53,59,61,67,71,73]
n=len(Q);g=w=4;M=comb(n,2)*(n-1)*w
check(makeprimes())