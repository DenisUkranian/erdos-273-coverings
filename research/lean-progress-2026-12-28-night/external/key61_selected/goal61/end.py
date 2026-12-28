from far import sieve,up,ps
from summary import x,H,tau,M,Z,np
import json,sys
from math import ceil,prod
from fractions import Fraction as F
from pathlib import Path
if not __debug__:raise RuntimeError
qs=[2,3,5,7,11,17,19,23,29]
caps=[120]*4+[194,173,165,184,176]
A=[(p,F(c,120))for p,c in zip(qs,caps)]
B1=prod(1+c/(p-1) for p,c in A)/2
B4=prod(1+c*(15*p**3+5*p**2+5*p-1)/(p-1)**4 for p,c in A)/2
V=10**30;R=10**24;L=10**15;N=36
def cap(p):return 165 if p<=61 else 150 if p<=127 else 135 if p<=331 else 150 if p<=631 else 185 if p<=65536 else 150
def tail4(G):
 # G is E3^K after the last prime up to 65536.
 assert max((1+i*(i+1)//2)**4*3**(15-i) for i in range(16))<=324*3**15
 total=0
 for p in sieve(2**22):
  if p<=65536:continue
  total+=up(G,(p-1)**4)
  G+=up(3*G,p-3)
 D=(1-F(10,64*22))**(-64);assert D<8
 total+=ceil(G*D*2/(22*2**66*(1-D/8)))
 return ceil(F(2187,512)*324*total*B4*L/V)
def external():
 G=V;G3=V;law=[V]+[0]*N
 d=[0]*65540;lin=0;above=0
 for q in ps:
  if q<31:continue
  c=cap(q);k=q-1
  # omitted large internal states, height h replacing tau
  for i,v in enumerate(law):
   y=1+i*(i+1)//2
   a=c*y;b=(c-100)*k
   lin+=up(v*a,100*k)
   h=b//a+1
   d[h]+=up(v*(a*h-b),100*k)
   d[h+1]+=up(v*(b-a*(h-1)),100*k)
  above+=up(G*704*c,4**37*100*k)
  G3+=up(G3*c*2,100*(q-3))
  G+=up(G*c*3,100*(q-4))
  e=[0]*(N+1)
  for i,u in enumerate(law):
   e[i]+=up((100*q-c)*u,100*q)
   for j in range(1,N+1-i):e[i+j]+=up(c*(q-1)*u,100*q**(j+1))
  law=e
 out=[];z=0;s=above
 for t in d:s+=t;z+=s;out.append(z)
 return out,lin+above,tail4(G3)
def weights():
 w=[F(4,35)]
 for p,c in zip([11,13,17,19,23,29],[194,0,173,165,184,176]):
  w=[t*(1-F(c,120*p))for t in w]+[t*F(c*(p-1),120*p) for t in w]
 return w
def err():
 prices,lin,t=external()
 w=weights()
 below=sum((int(w[j]*R)//n)*k*R for n,k,j in zip(x.tolist(),tau.tolist(),M.tolist()))
 print('first',float(B1),float(B1-F(below,R**2)),'factor',lin/V,'fourth',t,flush=True)
 need=B1-F(below,R**2)
 if Path('outside.bin').exists():
  v=np.fromfile('outside.bin',dtype=[('x','<u8'),('h','<u4'),('t','<u4'),('m','<u4')])
  r=0;l=0
  ww=[int(y*R) for y in w]
  assert int(v['h'].max())<=65536
  for n,h,s,j in v.tolist():
   a=ww[j]//n;r+=a*prices[h];l+=a*s
  need-=F(l,R)
  assert need>=0
  print('missing',float(need),'sieve',up(L*r,V*R),flush=True)
  t+=up(L*r,V*R)
 return t+ceil(L*lin*need/V)
def evaluate(files):
 base=json.load(open('up61.json'))
 fees=[np.fromfile(name+'.bin','<u8').tolist() for name in files]
 assert all(len(f)==len(x) for f in fees)
 w=weights();ww=[int(a*R) for a in w]
 g=[[0]*48 for a in fees]
 for i,(n,j,z) in enumerate(zip(x.tolist(),M.tolist(),Z.tolist())):
  a=ww[j]//n
  for t,f in zip(g,fees): t[2*z+int(n%7==0)]+=a*f[i]
 cost=err()
 print('error',cost,flush=True)
 results=[]
 for i,(tag,rows,mass)in enumerate(base):
  rows=[[6*v for v in w for _ in (0,1)]for w in rows]
  if i in (55,62,72,77):
   from compact import extra
   rows+=extra(i,tag)
  p=[min(up(sum(a*b for a,b in zip(y,t))*10,1152*R)for y in rows) for t in g]
  results.append((mass-sum(p)-cost,i,mass,*p))
 for e in sorted(results)[:10]:print(*e)
 assert min(e[2]for e in results)==43359107660616 and len(results)==80
 print("ratio17",min(e[0]*10**17//e[2]for e in results))
if __name__=='__main__':evaluate(sys.argv[1:])
