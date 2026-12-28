"""Localize the first or second smallest exterior prime by two independent sums."""
from rank import group,M,delta,L,U,up,w,s,F,C,ceil,power,S
from math import comb
N=36
start=[S]+[0]*N
def update(y,m,q,n,a,b):
 m=up(m*power(S+up(S*a,b*(q-2)),n,True),S)
 if n==1:
  h=0;out=[]
  for x in y:
   out.append((x*(b*q-a)*q+h*a*(q-1))//(b*q*q))
   h=x+h//q
  return out,m
 mass=power(S-up(S*a,b*q),n,False)
 terms=[mass]+[0]*N
 for j in range(1,min(n,N)+1):
  mass=mass*(n+1-j)*a*(q-1)//(j*(b*q-a)*q)
  if not mass:break
  for t in range(N+1-j):
   v=mass*comb(j+t-1,t)//q**t
   if not v:break
   terms[j+t]+=v
 return [sum(terms[j]*y[i-j]for j in range(i+1))//S for i in range(N+1)],m
def grid(X):
 block=[]
 for q,n,a,b in group():
  if q>65536:tag=q
  else:tag=(q>>max(q.bit_length()-7,0),q.bit_length(),q>X)
  if block and tag!=prev:
   yield block
   block=[]
  prev=tag;block.append((q,n,a,b))
 if block:yield block
def specs(k,r,h):
 out={}
 for i in range(N+1):
  for j in range(N+1):
   z=i+j
   if z==0:continue
   # Of the slot subsets, exclude low ranks with >=h small bases.
   target=sum(comb(i,d)*sum(comb(j,f)for f in range(max(0,1-d),min(r-2-d,j)+1)) for d in range(max(0,h),min(i,r-2)+1))
   t=(1<<z)-target
   if t>1:out[i,j]=(t,k*((1<<z)-1))
 return out
def price(law,miss,P,rate,states):
 a,b=P.numerator,P.denominator
 bill=miss*(s[1]+delta*(U//L))*b
 for i,m in law.items():
  term=states.get(i)
  if term is None:continue
  t,j=term
  r=max(0,a-b*j);u=b*t
  h=min(len(s)-1,1+r//u)
  val=u*(s[h]+delta*(U//L))-w[h]*r
  bill+=m*min(val,(u-b)*(s[1]+delta*(U//L)))
 return up(bill*rate,S*S*S*b*(U//L))
def run(X,plans):
 models=[[specs(k,r,h-b)for k,r,h in plans] for b in (0,1)]
 direct=specs(0,2,0)
 lo,hi=start,start
 x=y=S
 costs=[0]*len(plans)
 f=0;rec={}
 for block in grid(X):
  p=block[0][0]
  if p>65536 and (p-1)&(p-2)==0:rec[(p-1).bit_length()-1]=(costs.copy(),f)
  for q,n,a,b in block:
   if q<=X:lo,x=update(lo,x,q,n,a,b)
   else:hi,y=update(hi,y,q,n,a,b)
  law={(i,j):u*v for i,u in enumerate(lo) if u for j,v in enumerate(hi) if v}
  miss=x*y-sum(m<<(i+j) for (i,j),m in law.items())
  assert 0<=miss<=x*y
  P=min(F((a-b)*(q-1),a) for q,n,a,b in block)
  rate=sum(up(S*n*a,b*(q-1)) for q,n,a,b in block)
  if p>=65537:f+=price(law,miss,P,rate,direct)
  for i,model in enumerate(models[int(p<=X)]):
   costs[i]+=price(law,miss,P,rate,model)
 rec[29]=(costs.copy(),f)
 base={int(v[0]):int(v[-1]) for v in (line.split() for line in open('low.log'))}
 unit=F(6239160,1758267269)
 for i,(k,r,h)in enumerate(plans):
  for ell in [17,18,19,20,21,22,23,24,25,26,27,28,29]:
   a,b=rec[ell]
   g=base[k]-a[i]-(f-b)-8453175642-17660877450
   if g<=0:continue
   t=ceil(F(g,M)/unit)-1
   density=int((g-M*t*unit)/(C*(1-t*unit)))
   assert density>0 and t>=0
   print(X,k,r,h,ell,a[i],f-b,g,t+1,density,flush=True)

if __name__=='__main__':
 run(512,[(0,8,1)])
 run(1021,[(0,8,1)])
 run(4096,[(0,8,2),(4,9,1),(5,11,1)])
 run(16384,[(4,9,2),(5,11,2),(5,12,2)])
