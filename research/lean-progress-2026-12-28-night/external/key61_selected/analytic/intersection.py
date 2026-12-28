from itertools import combinations,product
from math import prod,ceil
from fractions import Fraction as F
P=[31,37,41,43,47,53,59,61,67,71,73,79]
w=[F(165 if p<=61 else 150,100*p)for p in P]
q={(int(s),int(m)):(int(a),int(b)) for line in open('meet.log')if line[0].isdigit()for s,m,a,b in [line.split()]}
Z=7480318718637-371797289454
def verify(m):
 def price(S):
  u=sorted(S);t=len(u)
  return ceil(prod(w[i]for i in u[:-1])*(q[t-1,min(m,6)][0]+w[u[-1]]*q[t,min(m,6)][1]))
 side=sum(price(S)for S in combinations(range(m),3))
 print(m,'sides',side,'extras',[(n,side+q[0,n][1])for n in (7,8,9)])
 n=min([n for n in (7,8,9) if side+q[0,n][1]<Z],default=10)
 assert n==8
 # size of F padded to n-1
 l=m+n-3
 d=list(range(l));cache={S:price(S)for i in [2,3,4]for S in combinations(d,i)}
 def pe(S):return cache[tuple(sorted(S))]
 res=0
 for I in combinations(d,2):
  D=[i for i in d if i not in I]
  for A in combinations(D,m-2):
   B=[i for i in D if i not in A]
   r=pe(I)+sum(pe(S)for S in product(I,A,B))+sum(pe(a+b)for a in combinations(A,2)for b in combinations(B,2))
   res=max(res,r)
 print('test',m,n,l,res,Z-res,flush=True)
 return max(res,side+q[0,n][1])
Y=max(verify(m) for m in (4,5,6,7))
import csv
rows=list(csv.DictReader(open('improved.csv')))
assert len(rows)==80 and min(int(row['balance'])for row in rows)==7480318718637
assert Y==6678487819561
g=min(F(int(row['balance'])-371797289454-Y,int(row['mass']))for row in rows)
print('required17',ceil(g*10**17),'local',ceil(g/F(1185921,323545760000)))
