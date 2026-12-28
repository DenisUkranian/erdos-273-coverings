from fractions import Fraction as F
from math import comb, prod, isqrt, gcd
from itertools import combinations
from collections import defaultdict
from bisect import bisect_right
from functools import lru_cache

Q=[79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,173,179,181,193,197,199,211,223,227,229]
D=22_619_520
n=len(Q);g=3;w=2;M=comb(n,2)*(n-1)*w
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
def capacity(P):
 assert set(Q+[a,b]).issubset(P) and len(set(Q+[a,b]))==n+2
 pp=[p for p in P if p<=29 and p!=13]
 ds=[d for y in range(1,isqrt(D)+1) if D%y==0 for d in {y,D//y}]
 assert 10**15>2*D*21_324_245 and D<2**32
 assert prod(p**sum(D%(p**i)==0 for i in range(1,33)) for p in pp)==D
 def available(t):
  u=prod(t);cnt=0
  for d in ds:
   m=2*d*u;r=m+1
   if pow(2,m,r)!=1 or pow(3,m,r)!=1:continue
   if any(r%p==0 for p in P[:15] if r!=p):continue
   if all(any(pow(y,m,r)==1 and gcd(pow(y,m//p,r)-1,r)==1 for y in range(2,2048)) for p in [p for p in pp if 2*d%p==0]+t):
    cnt+=1
  return cnt
 assert min(available([a])-a+1,available([b])-b+1)>=0
 assert min(sum(available([q]+t) for t in ([],[a],[b],[a,b]))-q+g*(n-1) for q in Q)>=0
 r=min(sum(available([p,q]+t) for t in ([],[a],[b])) for p,q in combinations(Q,2))
 l=min(available([p,q,a,b]) for p,q in combinations(Q,2))
 print("capacity",r,l)
 assert r>=(g*g-w)*(n-1) and l>=w*(n-1)
 print('Pair capacities',r,l,'M',M,flush=True)
def moments():
 d=F(min(Q),min(Q)-1)
 A=[F(1)]
 for h in range(1,n+1):
  u=F((n-h)*(n-h-1)*w+2*h*(n-h)*g,n*(n-1)*w*prod((n-1-i)*g for i in range(h))) if h<n else F(0)
  v=F(1,M*prod((n-2-i)*g for i in range(h-2))) if h>=2 else F(0)
  A.append(comb(n,h)*max(u,v))
 t=F(a,a-1)*F(b,b-1)
 tp=(1+F(a,a-1))*(1+F(b,b-1))
 direct=up(t*A[2]*d*d+(tp-1)*A[3]*d**3+tp*sum(A[h]*d**h for h in range(4,n+1)))
 mats=[]
 for l in (1,2,3,4,5,n):
  sums=[F(0)]*4;ss=[[F(0)]*4 for _ in range(4)]
  for i in range(1,l+1):
   sums[min(i,3)]+=A[i]*d**i
   for j in range(1,l+1):
    for m in range(max(0,i+j-n),min(i,j)+1):
     r=i+j-m
     ss[min(i,3)][min(j,3)]+=A[r]*comb(r,i)*comb(i,m)*(1+F(1,min(Q)))**m*d**(i+j)
  mats.append(([up(v)for v in sums],[[up(v)for v in row]for row in ss]))
 pin=defaultdict(F)
 for h in range(1,H+1):
  for j in range(1,H+1):
   pin[min(h,j),max(h,j)]+=F((a-1)*(b-1),a**h*b**j)
 tail=up(tp-sum((1+h)*(1+j)*v for (h,j),v in pin.items()))
 gross=up(sum(A[h]*d**h for h in range(n+1)))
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
  p=R[i];j=i+1 if p<3000 else bisect_right(R,p*101//100)
  c=122 if p<257 else 136 if p<3000 else 152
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
def check(P,targets=(17737,12979,7435,807)):
 direct,rows,tp,tail,gross=moments()
 losses=[0,direct,2*direct,3*direct]
 for p,c,count,prob,m2,m8 in account(P):
  err=ceildiv(gross*(tail*m2+ceildiv(tp*m8,4**S)),Z**2)
  for k in range(1,4):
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
 for k,L in enumerate(losses):
  e=ceildiv((Z-L)*M,Z)
  print('k',k,'loss <=',ceildiv(L*10**9,Z),'/ 1e9. E >=',e,flush=True)
  assert e>=targets[k]
if __name__=='__main__':
 P=makeprimes()
 check(P)
 capacity(P)
