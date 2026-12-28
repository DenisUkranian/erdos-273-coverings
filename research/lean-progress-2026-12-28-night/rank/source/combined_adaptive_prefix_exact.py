#!/usr/bin/env python3
"""Exact source prefix comparator, full original cap omitted first moment."""
import sys,json,gzip
from pathlib import Path
from fractions import Fraction as F
from math import ceil,prod
import numpy as np
D=Path(sys.argv.pop(1)).resolve();source=Path(sys.argv.pop(1)).resolve()
sys.path.insert(0,str(Path.cwd()))
from external import *
rows=json.load(open('paired.json'));mat=json.loads(gzip.decompress((D/'pure_matrix_fast.json.gz').read_bytes()));M=mat['M'];mass=mat['masses'];W=[np.array(h,dtype='i8')for t,h,r in rows]
tab,_,_,_=getdata('multi.log');lines=source.read_text().splitlines();dsmall=B[0]-F(int(lines[0].split()[1]),U);assert dsmall>0
rec={}
for l in lines[1:]:
 s=l.split();q=int(s[1]);e=int(s[3]);assert s[4]=='costs' and s[-2]=='gain'
 C=np.array([int(z)for z in s[5:-2]],dtype='i8').reshape(2,24);assert np.all(C[1]<=C[0]);assert int(C.max())*192*24<2**63
 rec[q]=(e,C)
qs=sorted(rec);assert qs==[31,37,41,43][:len(qs)]
E,C=rec[31];assert all(rec[q][0]==E for q in qs)
# Charge omitted earlier powers and missing inner grid, disjointly.
extra=F(0);pfull=F(1);ptrim=F(1)
for q in qs:
 c=F(tab[q][0],100)
 extra+=c/(q-1)*(B[0]*(pfull-ptrim)+ptrim*dsmall)
 print(q,'prior full',float(pfull),'prior retained',float(ptrim),'extra',ceil(extra*L))
 pfull*=1+c/(q-1)
 ptrim*=1+c*sum(F(1,q**a)for a in range(1,E+1))
val=[[ceil(F(int((w@cost).min())*M,192*m)+extra*L)for w,m in zip(W,mass)]for cost in C]
assert all(b<=a for a,b in zip(*val))
for k,key in [(0,'fixed'),(1,'adaptive')]:print(key,'max',max(val[k]),'min',min(val[k]),'worst',val[k].index(max(val[k])),'remaining prefix M',M-max(val[k]))
print('certified maximum-bound reduction',max(val[0])-max(val[1]),'minimum all-row reduction',min(a-b for a,b in zip(*val)))
