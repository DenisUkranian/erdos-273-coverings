from itertools import permutations
from math import gcd
import numpy as np
import ast
def compress(a,j,p):
 t=np.moveaxis(a,j,-1)
 n=t.shape[-1];s=t.sum(axis=-1)
 out=[];k=p
 while k<=n:
  best=t.reshape(*t.shape[:-1],n//k,k).sum(axis=-2).max(axis=-1)
  out.append((s-best)*(k//p));s=best;k*=p
 out.append(s*(n-n//p))
 return np.stack(out,axis=j)
def extra(i,tag):
 assert i in (55,62,72,77)
 c,t,d,f,r,k,v,r42=ast.literal_eval(tag[3:])
 rows=[(4,0),(6,1),(12,3),(10,0),(16,2),(18,5),(36,17 if c==5 else 11)]
 assert t==2 and d in (2,6) and k==100 and v==3 and c in (5,11)
 rows.extend([(30,2),(60,14 if d==2 else 6),(42,3)])
 if c==11:assert (f,r,r42)==(42,3,-1)
 else:assert (f,r,r42)==(28,1,3);rows.append((28,1))
 b,c,d,e=np.ogrid[:16,:9,:5,:7];a=np.ones((16,9,5,7),dtype='i8')
 for m,r in rows:
  assert 5040%m==0 and 0<=r<m
  a[((b-r)%gcd(16,m)==0)&((c-r)%gcd(9,m)==0)&((d-r)%gcd(5,m)==0)&((e-r)%gcd(7,m)==0)]=0
 out=[]
 for order in permutations(range(4)):
  if (60,6) in rows and order[0]!=2:continue
  y=a
  for j in order:y=compress(y,j,(2,3,5,7)[j])
  assert y.shape==(5,3,2,2)
  out.append(y[1:].reshape(-1).tolist())
 assert all(0<=v<=1152 for x in out for v in x)
 return out
