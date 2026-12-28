"""Independent Rankin bounds on the inner factor, and the entire mixed modulus."""
from rank import group,L,F,up,C,M,ceil
from math import isqrt,factorial
small=dict(zip([2,3,5,7,11,13,17,19,23,29],[F(i,120)for i in [120]*4+[200,205,209,196,234,235]]))
def rat(n,t,z):
 if t==0:return F(1)
 d=2**22
 x=n**t*d**z
 lo=d-1;hi=2*d
 while hi**z<x:hi*=2
 while hi>lo+1:
  m=(lo+hi)//2
  if m**z>=x:hi=m
  else:lo=m
 assert hi**z>=x
 return F(hi,d)
def values(t,z):
 x=L
 for p,c in small.items():
  y=rat(p,t,z)
  x=ceil(x*(1+c*y/(p-y) if p!=2 else y/(p-y)))
 v=0;T={}
 for q,n,a,b in group():
  if q>=65537 and (q-1)&(q-2)==0:T[(q-1).bit_length()-1]=F(v,L)
  y=rat(q,t,z)
  v+=ceil(n*L*F(a,b)*y/(q-y))
 T[29]=F(v,L)
 return x,T
def price(vals,l,r,s):
 x,t=vals
 return ceil(x*sum(t[l]**i/factorial(i) for i in range(2,r))/2**s)
def run():
 va={z:values(1,z) for z in (2,3,4,5,6,7,8)}
 x,y=values(0,1)
 data=[(0,7,20),(0,8,17),(0,8,20),(4,9,19),(5,10,25),(5,10,29),(5,11,21),(5,12,21)]
 for k,r,l in data:
  a=next(s.split()for s in open('rank.log')if s.startswith('k %d r %d l %d '%(k,r,l)))
  rem=int(a[11])+17660877450
  best=10**4
  for z,(u,t) in va.items():
   v=price((u,t),l,r,0)
   h=0
   while (1<<h)*rem<4*v:h+=1
   if z*h<best:best,den,fee=z*h,z,price((u,t),l,r,h)
  v=price((va[2][0],y),l,r,0)
  j=0
  while (1<<j)*rem<4*v:j+=1
  extra=price((va[2][0],y),l,r,j)
  gap=rem-fee-extra
  unit=F(6239160,1758267269)
  t=ceil(F(gap,M)/unit)-1
  density=int((gap-M*t*unit)/(C*(1-t*unit)))
  assert gap>0 and density>0 and t>=0
  print(k,r,l,best,den,fee,2*j,extra,gap,t+1,density)
if __name__=='__main__':run()
