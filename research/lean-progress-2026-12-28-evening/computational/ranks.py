"""Integer checks for the simultaneous rank estimates. No NumPy needed."""
from fractions import Fraction as F
from math import isqrt,comb
from pathlib import Path
from ast import literal_eval
if not __debug__:raise RuntimeError('enable assertions')
root=Path(__file__).resolve().parent
L=10**15
M=22775667648587; C=F(256547291,8294400)
t=F(858,100000)
w=F(6239160,1758267269)
g={int(r.split()[1]):int(r.split()[9])for r in (root/'fast.log').read_text().splitlines()if r.startswith('cap ')}
assert g=={4:2227896105908,5:195647617854,6:-2951498630616}
density=int((g[5]-M*t)/(C*(1-t)))
print('t',t,'density',density)
for j in (4,5):
 h=(g[j]*w.denominator-1)//(M*w.numerator);z=h*w
 print('D',j,h+1,'density',int((g[j]-M*z)/(C*(1-z))))
gt=(938*g[5]+62*g[6])//1000
print('cap 5.062 gap',gt,'density',int(gt/C))
lines=(root/'multi.log').read_text().splitlines()
c={int(q):int(a) for _,q,a,*v in (r.split() for r in lines if r.startswith('q '))}
Q=[tuple(map(int,s.split()))for s in (root/'shifts.txt').read_text().splitlines()]
sieve=bytearray([1])*65537
for i in range(2,257):
 if sieve[i]:sieve[i*i::i]=bytes((65536-i*i)//i+1)
assert [q for q,u in Q]==[i for i in range(31,65537) if sieve[i]]
schedules={}
for line in (root/'schedules.txt').read_text().splitlines():
 h,b,plan=line.split(' ',2)
 h=int(h);b=int(b);plan=literal_eval(plan)
 assert b in (2,4) and plan[0][0]==31 and all(r==0 or 2<=r<=23 for q,r in plan)
 assert set(q for q,r in plan)<=set(q for q,u in Q)
 schedules[h]=[b,dict(plan),0,0,0]
assert sorted(schedules)==[3,4,5,6,7,10,15,20,25]
U=10**52
J=24
def up(n,d):return (n+d-1)//d
def power(x,b):
 z=x
 while b>1:
  h=z*U;z=1+isqrt(h-1) if h else 0;b//=2
 return up(x*z,U)
P=[U]+[0]*(J-1)
E={b:[U]+[0]*J for b in (2,4)}
B={r:[sum(comb(k,j)for j in range(r-1,k+1))for k in range(J)] for r in range(2,24)}
for q,u in Q:
 p=q-1;A=c[q]if q<=1531 else 160
 n=A*p;d=100*p+A*u
 assert n>d>0 and n<q*d
 f=[max(0,5*n*(2**k-1)+(d-n)*p) for k in range(J)]
 k0=next(k for k,y in enumerate(f)if y>0)
 H=[U]
 for z in P:H.append(H[-1]-z)
 assert H[-1]>=0
 use={};saving={}
 for b in (2,4):
  x=power(up(U*n,d*q),b)
  G=E[b]
  S=[0]*(J+2)
  for j in range(J,-1,-1):
   tail=power(H[k0-j],b) if k0>j else U
   S[j]=S[j+1]+up(G[j]*tail*x,U**2)
  use[b]=S
  G[J]+=up(x*(G[J-1]+G[J]),U)
  for j in range(J-1,0,-1):G[j]+=up(x*G[j-1],U)
 for entry in schedules.values():
  b,plan,r,s,a=entry
  r=plan.get(q,r)
  entry[2]=r
  if not r:continue
  if r not in saving:
   saving[r]=sum(z*min(y*q,5*n*h*p)for z,y,h in zip(P,f,B[r]))//(d*p*q)
  entry[2:]=r,s+saving[r],a+use[b][r-1]
 P=[(v*(d*q-n)+z*n)//(d*q)for v,z in zip(P,[0]+P[:-1])]
for h,(b,plan,r,s,a) in schedules.items():
 m=F(s,U)+t-h*w
 assert m>0 and a>0
 bound=m**(b+1)/(5*F(a,U))**b
 N=int(bound)+1
 print('h',h,'minrank',min(v for v in plan.values()if v),'b',b,'gain_floor',s,'sum_ceil',a,'min_slots',N,'min_divisors',up(N,5))
