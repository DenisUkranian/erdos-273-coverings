"""Rational tail bounds for the unrestricted family, using the Shearer submeasure."""
from fractions import Fraction as F
from math import ceil,factorial,prod,isqrt
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent/'package'))
from finite import root
from screen import ratio
assert __debug__
D=10**15
R=F(94,100)
M=22775667648587
G=M*R-20741952539915
C=F(256547291,8294400)
small=dict(zip([2,3,5,7,11,13,17,19,23,29],[F(i,120) for i in [120]*4+[200,205,209,196,234,235]]))
caps={int(f[1]):F(int(f[2]),100)/R for f in (row.split() for row in (Path(__file__).resolve().parent/'package/multi.log').open() if row.startswith('q '))}
uniform=False
def cap(p):
 if uniform:return F(1)
 if p<31:return small[p]
 return caps[p] if p<=1531 else (F(8,5) if p<=65536 else F(3,2))/R
def expup(x):
 assert 0<=x<64
 return (1-x/64)**(-64)
def initial(e):
 def rt(p):return root(p,k=e,d=2**22)
 h=20
 z=bytearray(b'\1')*(1<<(h-1))
 z[0]=0
 for p in range(3,isqrt(2**h)+1,2):
  if z[p//2]:
   i=p*p//2
   z[i::p]=bytes(len(range(i,len(z),p)))
 m=D//2
 a=0
 t=D
 for p in [2]+[j for j in range(3,65536,2) if z[j//2]]:
  c=cap(p)
  m=ceil(m*(1+c*F(7*p*p-2*p+1,(p-1)**3)))
  y=rt(p)
  t=ceil(t*(1+c*y/(p-y)))
  if p>=31:a+=ceil(D*c/(p-1))
 c=cap(65537)
 lo=2**16
 blocks=[]
 while lo<2**h:
  hi=min(2**h,lo+2*(lo//128))
  n=z.count(1,lo//2,hi//2)
  blocks.append((lo,hi,n))
  lo=hi
 seen=sum(z)+1
 for row in (Path(__file__).resolve().parent/'PrimeCounts.tsv').read_text().splitlines():
  j,i,l,r,n,v=map(int,row.split())
  assert l==lo+1 and r==lo+2**(j-4) and v==seen+n
  blocks.append((lo,r,n))
  seen=v
  lo=r
 assert lo==2**33
 inner=prod(1+c/(p-1) for p,c in small.items())/2
 out={}
 for lo,hi,n in blocks:
  p=lo+1
  if lo>=2**24 and (lo & (lo-1))==0:out[lo.bit_length()-1]=(m,t,F(a,D),inner)
  m=ceil(m*expup(c*n*F(7*p*p-2*p+1,(p-1)**3)))
  y=rt(hi)
  t=ceil(t*expup(c*n*y/(lo-y)))
  a+=ceil(D*c*n/lo)
 out[33]=(m,t,F(a,D),inner)
 return out,blocks
def tailbound(k,ini,blocks):
 m=ini[k][0]
 total=0
 for lo,hi,n in blocks:
  if lo<2**k:continue
  p=lo+1
  m=ceil(m*expup(F(3*n,2)*F(7*p*p-2*p+1,(p-1)**3)))
  total+=ceil(F(2*m*n,lo**3))
 j=33
 B=expup(F(22,j))
 assert B<4 and F(3,2)*F(7*65537**2-2*65537+1,65536**2)<11
 return total+ceil(4*m*B/(j*4**j)/(1-B/4))
def verify(k,L,s,e,ini,blocks):
 tail=ceil(rho*tailbound(k,ini,blocks))
 _,v,A,inner=ini[k]
 assert L%e==0 and A<s+1
 large=ceil(F(v,2**(L//e)))
 ranks=ceil(D*inner*A**s/factorial(s)/(1-A/(s+1)))
 rem=G-R*(tail+large+ranks)
 print('k L s e',k,L,s,e,'A',A,'tail',tail,'large',large,'rank',ranks,'rem',rem,flush=True)
 assert rem>0
 t=target
 assert rem>M*t
 density=int((rem-M*t)/((R-t)*C))
 print('threshold',t,'density',density)
 for j in [2,3,4,5]:
  cost=R*prod(cap(p)/p for p in [31,37,41,43,47][:j])
  print('minimum deletions of rank at least',j,'to attain the criterion',1+int(t/cost))
 assert density>0
 return density
def tripleratio(r):
 # Z_n^0 with every available pair and triple, n<=3.
 a=F(108,100)
 b=F(94,100)
 v=b+F(7,100)
 w=b+F(7,400)
 h=F(7,100)*v
 j=F(7,400)*w**2
 z=[F(1),a,a**2-h,a**3-3*a*h-j]
 for n in range(1,4):
  assert z[n]>=r*z[n-1]>0
  if n>=2:assert z[n]>=r*v*z[n-2]
  if n>=3:assert z[n]>=r*w**2*z[n-3]
 print('three-axis ratios',z[3]/z[2],z[3]/(z[1]*v),z[3]/w**2)
if __name__=='__main__':
 path=Path(__file__).resolve().parent
 assert 'total 20741952539915 MR' in (path/'shearer.log').read_text()
 assert sorted(caps)[:5]==[31,37,41,43,47]
 assert [cap(p)/p for p in sorted(caps)]==sorted((cap(p)/p for p in caps),reverse=True)
 rho=ratio()
 print("cubic sieve bound",rho)
 for R,params in [(F(94,100),[(25,231,15,0),(27,273,16,25),(29,287,16,26)]),(F(9259,10000),[(26,245,16,0),(27,273,16,10),(29,301,17,"13.1")])]:
  if R<F(94,100):tripleratio(R)
  caps={int(f[1]):F(int(f[2]),100)/R for f in (row.split() for row in (path/'package/multi.log').open() if row.startswith('q '))}
  G=M*R-20741952539915
  print('ratio',R,'gap',G)
  ini,blocks=initial(7)
  for k,L,s,permille in params:
   target=F(str(permille))/1000
   verify(k,L,s,7,ini,blocks)
 uniform=True
 small=dict.fromkeys(small,F(1))
 ini,blocks=initial(6)
 k,s=29,17
 tail=ceil(rho*tailbound(k,ini,blocks))
 _,v,A,inner=ini[k]
 assert A<s+1
 ranks=ceil(D*inner*A**s/factorial(s)/(1-A/(s+1)))
 assert 'stage 71 min 77353105832 row 32 ordinary 379940' in (path/'joint/result.log').read_text()
 for L in (330,360):
  large=ceil(F(v,2**(L//6)))
  rem=379940-tail-large-ranks
  print("uniform k L s",k,L,s,"tail",tail,"large",large,"rank",ranks,"band",rem)
  assert rem>0
 print('PASS')
