#!/usr/bin/env python3
"""Independent CRT-literal and explicit phase-profile arithmetic checks."""
import sys,json,gzip,itertools
from pathlib import Path
from math import prod
D=Path(sys.argv[1]);F=Path(sys.argv[2]);mat=json.loads(gzip.decompress((D/'pure_matrix_rank_joint_row8_phases.json.gz').read_bytes()));old=json.loads(gzip.decompress((D/'pure_matrix_rank_joint_full.json.gz').read_bytes()));M=mat['M'];m8=old['masses'][8]
core=[(4,0),(6,1),(12,3),(10,0),(16,2)];wanted={(r,l)for r in range(0,18,2)for l in range(2,36,4)if l%18!=r};seen=set();N=(16,9,5);P=(2,3,5);Q=list(itertools.permutations(range(3)))
def compress(a,shape,axis):
 n=shape[axis];p=P[axis];other=[i for i in range(3)if i!=axis];res={};nshape=list(shape)
 # explicit residue-class summation, no reshape/axis compression library
 for o in itertools.product(*(range(shape[i])for i in other)):
  b=[0]*3
  for i,u in zip(other,o):b[i]=u
  v=[]
  for j in range(n):b[axis]=j;v.append(a[tuple(b)])
  s=sum(v);k=p;out=[]
  while k<=n:
   best=max(sum(v[j]for j in range(r,n,k))for r in range(k))
   if not(axis==0 and k==2):out.append((s-best)*(k//p))
   s=best;k*=p
  out.append(s*(n-n//p));nshape[axis]=len(out)
  for j,z in enumerate(out):b[axis]=j;res[tuple(b)]=z
 return res,tuple(nshape)
for i,(tag,W,m)in enumerate(mat['profiles'][8:80],8):
 r,l=map(int,tag.split('_')[-2:]);assert (r,l)in wanted and (r,l)not in seen;seen.add((r,l));assert m==m8
 a={(x%16,x%9,x%5):int(not any(x%q==s for q,s in core+[(18,r),(36,l)]))for x in range(720)};assert len(a)==720
 for k,order in enumerate(Q):
  v,shape=a,N
  for axis in order:v,shape=compress(v,shape,axis)
  assert shape==(4,3,2)and W[k]==[v[x]for x in sorted(v)]
assert seen==wanted
print('independent exact CRT row8 phases 72 × 6 profiles',flush=True)
raw={int(s[1]):(int(s[2]),list(map(int,s[3:])))for s in (l.split()for l in open(F/'multi.log')if l.startswith('q '))}
checks=0
for q in [31,37,41,43,67,127,251]:
 c,v=raw[q];p=q-1;den=100*p;R=mat['rows'][str(q)]['J'];O=old['rows'][str(q)]['J'][8]
 up=lambda n,d:(n+d-1)//d;y=lambda j:max(0,c*j-(c-100)*p)
 for i,(tag,W,m)in enumerate(mat['profiles'][8:80],8):
  a=[]
  for j in range(q):
   x=min(up(sum(w[b]*v[b*q+j]for b in range(24)),192)for w in W);a.append(up(M*x,m8))
  for j in range(1,q):a[j]=min(a[j],a[j-1]+up(M*(c+y(j-1)-y(j)),den))
  J=[min(O[j],x+up(M*y(j),den))for j,x in enumerate(a)];assert J==R[i];checks+=q
print('independent exact pure matrix selected q all phase prices',checks)
