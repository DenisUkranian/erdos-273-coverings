from end import weights,cap,x,M,H,tau,L,up,ps,A,prod,F,ceil
import sys,csv,json,math
from collections import defaultdict
if not __debug__:raise RuntimeError
V=10**24
J=28
def big():
 small={};blocks=[]
 for ln in open('big.log'):
  name,*t=ln.split()
  a=[int(b)for b in t]
  if name=='small':small[a[0]]=a[1]
  elif name=='block':blocks.append(a)
  elif name=='rank':w=a
  elif name=='large':sl,et=a
  else:assert name=='mom';g0=a[0]
 assert [t[0] for t in blocks]==list(range(17,25))
 assert len(w)==J+1 and all(len(t)==J+4 for t in blocks)
 B=sum(t[1]for t in blocks);G=blocks[-1][2]
 assert et*7*185<2**128 and G*7*185<2**128
 return small,B,G,blocks,w,sl,et,g0
small,B,G,blocks,w,sl,et,g0=big()
def tables():
 b3=prod(1+c*(7*p*p-2*p+1)/(p-1)**3 for p,c in A)/2
 b1=prod(1+c/(p-1)for p,c in A)/2
 a=[int(t*V)for t in weights()]
 d=[0]*(int(H.max())+1)
 l=o=0
 for n,j,h,u in zip(x.tolist(),M.tolist(),H.tolist(),tau.tolist()):
  v=a[j]//n
  d[h]+=v
  l+=v*(u-h);o+=v*(u**3-h**3)
 r=[V//2]
 for v in d:r.append(r[-1]-v)
 assert r[-1]>=0
 return [up(v*L,V) for v in r],b1-F(l,V),b3-F(o,V)
def tail(b3):
 D=(1-F(22,64*27))**(-64)
 assert D<4
 return ceil(2*b3*(sl+ceil(et*2*D/(27*2**54*(1-D/4))))*L/V)
def conv(x,y):
 return [up(sum(x[j]*y[k-j]for j in range(k+1)),V) for k in range(J+1)]
def costs(a,kk):
 discount={}
 for line in open('newdelta.log'):
  p,k,s,*arr=map(int,line.split());discount[p,k,s]=arr
 for line in open('newpair.log'):
  p,k,s,*arr=map(int,line.split());discount[p,k,s]=[u+v for u,v in zip(discount[p,k,s],arr)]
 d=[V]+[0]*J;f=[0]*(J+1)
 vals=[defaultdict(int) for _ in kk]
 def add(q,c,s,z,scale=1):
  y=1+s*(s+1)//2
  for rep,h in enumerate(z):
   r=(1<<s)-y-(rep*((1<<(s-2))-1))
   if r<=0 or not h:continue
   for k,LUT in zip(kk,vals):
    t=k*r
    div=16
    cost=up(h*scale*c*t,100*(q-1)*div)
    for v in range(1,div+1):
     ind=min(len(a)-1,max(0,1+((q-1)*(c-100)*div-c*t*v)//(div*c*y)))
     m=a[ind]
     if not rep and (q,k,s) in discount:
      cut=discount[q,k,s][v-1]
      m-=cut*10**8*L//h
      assert m>=0
     LUT[m]+=cost
     if not ind:LUT[a[0]]+=(div-v)*cost;break
 for q in ps:
  if q<31:continue
  c=cap(q)
  for s in range(3,J+1):add(q,c,s,[d[s],f[s]])
  D=[];F0=[];R0=R1=0
  for j in range(J+1):
   D.append(up((100*q-c)*d[j]*q+(c*(q-1)*d[j-1]if j else 0),100*q*q))
   F0.append(up((100*q-c)*f[j]+c*(R0+R1),100*q))
   R1=up(R1+f[j]*(q-1),q)
   R0=up(R0*q+(d[j-1]*(q-1) if j else 0),q*q)
  d,f=D,F0
 for ell,S,Mom,*law in blocks:
  last=conv([u+v for u,v in zip(d,f)],law)
  t=1<<(ell-1)
  for s in range(3,J+1):add(t+1,150,s,[up(last[s]*S,V)],t)
 assert sum(up(cap(q)*V,100*(q-1)) for q in ps if q>=31)+up(150*B,100)<3*V
 for k,LUT in zip(kk,vals):LUT[L//2]+=up(G*k*3,4**(J+1))
 return vals
def main():
 a,b1,b3=tables()
 vals=costs(a,(1,2,3))
 print('heights',ceil(b1*L),ceil(b3*L),'far',tail(b3))
 print('small',[(p,ceil(b1*y*L/V)) for p,y in small.items()])
 print('rank',[(r,ceil(b1*sum(w[r:])*L/V)) for r in range(11,16)])
 for tab in vals:
  for m in (44000000000000,45500000000000,49000000000000):
   print('extra',m,up(sum(min(s,m)*v for s,v in tab.items()),V))
 json.dump({'far':tail(b3),'b1':ceil(b1*L),'tables':[sorted(t.items())for t in vals]},open('costs.json','w'),separators=(',',':'))
if __name__=='__main__':main()
