from gap import *
import bisect,os
from pathlib import Path
from itertools import accumulate
root=Path(__file__).resolve().parent
cut=20
pr=[q for q in ps if q>=31]
assert pr[0]==31 and pr[-1]==65521
c0=[int(a*V)for a in weights()]
pool=sorted((h,n,c0[j]//n,t) for h,n,j,t in zip(H.tolist(),x.tolist(),M.tolist(),tau.tolist()))
assert max(x)<=10**11 and max(H)<2500 and max(tau)<=3456
he=[t[0] for t in pool]
W=list(accumulate((v for h,n,v,t in pool),initial=0))
WH=list(accumulate((h*v for h,n,v,t in pool),initial=0))
need=B1-F(sum(v*t for h,n,v,t in pool),V)
assert need>=0 and all(0<h<=t and v>0 for h,n,v,t in pool)
def term(p,k,j,i):
 return up(z[k-j][i]*cap(p)*(p-1),(100*p-cap(p))*p**j)
z=[[V]]+[[0]for k in range(cut)]
choices=[];cdf=[0]
zero=V;linear=0;E2=V
for i,q in enumerate(pr):
 c=cap(q)
 linear+=up(E2*c,100*(q-1))
 E2+=up(E2*c,100*(q-2))
 b=(c-100)*(q-1)
 for k in range(cut+1):
  a=c<<k
  first=bisect.bisect_right(he,b//a)
  tot=a*(WH[-1]-WH[first])-b*(W[-1]-W[first])
  if tot and z[k][i]:
   choices.append((i,k,first,tot))
   cdf.append(cdf[-1]+up(zero*z[k][i]*tot,V*V*100*(q-1)))
  z[k].append(z[k][i]+sum(term(q,k,j,i)for j in range(1,k+1)))
 zero=up(zero*(100*q-c),100*q)
print('proposal',cdf[-1],flush=True)
def outer():
 assert sum(up(cap(q)*V,100*(q-1))for q in pr)+up(150*B,100)<3*V
 charge=heights()
 # independent upward-rounded convolution for K<=28
 a=[V]+[0]*J
 for q in pr:
  c=cap(q);b=[];s=0
  for h in a:
   b.append(up((100*q-c)*h+c*s,100*q))
   s=up(s+h*(q-1),q)
  a=b
 post=0
 for ell,S,Mom,*law in blocks:
  b=conv(a,law);r=1<<(ell-1)
  post+=up(charge(r+1,150,b,scale=r*S),V)
 t=tail(tables()[-1])
 items=[ceil(need*linear*L/V),ceil(B1*3*g0*L/(V*4**(cut+1))),post,ceil(B1*3*G*L/(V*4**(J+1))),t]
 print('corrections',*items,flush=True)
 masses=json.load(open('../dualwork/boost/final/boost61.json'))
 assert len(masses)==80
 m=min(row[2]for row in masses)
 h=F((m-sum(items))*V,L*cdf[-1])
 print('mass',m,'error',sum(items),'required',m-sum(items),'ratio',h,'per billion',int(h*10**9),flush=True)
 (root/'bound.txt').write_text(f'{m} {sum(items)} {cdf[-1]}\n')
class Discard(Exception):pass
def draw(t):
 span=1<<384
 def nextcell(left,right,s):
  nonlocal span,t
  assert 0<=left<right<=s and 0<=t<span
  lo=up(left*span,s);high=right*span//s
  if t<lo or t>=high:raise Discard
  span=high-lo;t-=lo
 slot=bisect.bisect_right(cdf,t*cdf[-1]//span)-1
 nextcell(cdf[slot],cdf[slot+1],cdf[-1])
 i,k,first,tot=choices[slot]
 q=pr[i];c=cap(q);a=c<<k;b=(c-100)*(q-1)
 base=a*WH[first]-b*W[first]
 target=t*tot//span+base
 l=first;r=len(pool)
 while r-l>1:
  m=(l+r)//2
  if a*WH[m]-b*W[m]<=target:l=m
  else:r=m
 nextcell(a*WH[l]-b*W[l]-base,a*WH[r]-b*W[r]-base,tot)
 h,n,v,s=pool[l]
 assert a*h>b
 seq=[];count=1;kk=k
 while k:
  full=z[k][i]
  y=t*full//span
  i=bisect.bisect_right(z[k],y,0,i+1)-1
  p=pr[i];right=z[k][i]
  for j in range(1,k+1):
   left=right;right+=term(p,k,j,i)
   if y<right:break
  assert left<=y<right<=full
  nextcell(left,right,full)
  seq.extend([p]*j);k-=j;count*=j+1
 assert kk==len(seq)
 u=t*count//span
 nextcell(u,u+1,count)
 return (n,h,s,q,c,kk,count,u,*seq)
def run():
 if len(sys.argv)==1:outer();return
 source=Path(sys.argv[1]).read_bytes()
 N,rem=divmod(len(source),48);assert rem==0
 dropped=0
 with open(sys.argv[2],'w')as f:
  for j in range(N):
   try:print(*draw(int.from_bytes(source[j*48:j*48+48],'big')),file=f)
   except Discard:
    print(0,file=f);dropped+=1
 print('draws',N,'discard',dropped)
run()
