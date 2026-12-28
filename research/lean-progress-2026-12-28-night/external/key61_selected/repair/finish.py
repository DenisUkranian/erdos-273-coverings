from bonus import *
from pathlib import Path
a,b1,b3=tables()
p=list(csv.DictReader(open("improved.csv")))
assert len(p)==80
tables0=[{}]+costs(a,tuple(range(1,9)))
assert len(tables0)==9 and tail(b3)==83849772386
with open('charges.csv','w')as f:
 w=csv.writer(f)
 w.writerow(['id','mass']+['z'+str(i)for i in range(9)])
 for i,row in enumerate(p):
  assert int(row['id'])==i
  m=int(row['mass'])
  z=int(row['balance'])-371797289454
  w.writerow([i,m]+[z-up(sum(min(s,m)*v for s,v in tab.items()),V) for tab in tables0])

C=prod(c for _,c in A)
price=prod(F(cap(p),100*p)for p in [31,37,41,43])
rows=list(csv.DictReader(open('charges.csv')))
for k in range(9):
 t=[(int(row['z'+str(k)]),int(row['mass']))for row in rows]
 gap=min(x for x,y in t)
 ratio=min(F(x,y)for x,y in t)
 n=ceil(ratio/price);v=(n-1)*price
 dens=min((x-y*v)/(1-v)/C for x,y in t)
 print(k,'min',gap,'ratio17',int(10**17*ratio),'pairs',max(0,n),'density15',int(dens)if n>0 else 0)
