#!/usr/bin/env python3
"""Refine row8 by all 72 even (m18,m36) phases already justified in
external Joint71.md/check71.py. Keep phases coherent across entire bound.
"""
import sys,json,gzip
from pathlib import Path
from fractions import Fraction as F
import numpy as np
base=Path(sys.argv.pop(1)).resolve();out=Path(sys.argv.pop(1)).resolve()
sys.path.insert(0,str(Path.cwd()));from external import *
import strip13 as st
mat=json.loads(gzip.decompress(base.read_bytes()));rows=json.load(open('paired.json'));assert len(rows)==len(mat['masses'])==80
core=[(4,0),(6,1),(12,3),(10,0),(16,2)];assert rows[8][0]=='local/'+str(core)
phases=[];mass8=mat['masses'][8];W=[]
for r in range(0,18,2):
 for z in range(2,36,4):
  if z%18==r:continue
  w=st.weights(core+[(18,r),(36,z)]);assert len(w)==6 and np.array(w).shape==(6,24)
  W.append(np.array(w,dtype='i8'));phases.append((f'row8_even_{r}_{z}',w,mass8))
assert len(phases)==72
M=mat['M'];data,*_=getdata('multi.log')
for q0,rec in mat['rows'].items():
 q=int(q0);p=q-1;cn=rec['c100'];den=100*p;x=np.array(data[q][1],dtype='i8').reshape(24,q);assert int(x.max())*24*192+191<2**63
 y=lambda h:max(0,cn*h-(cn-100)*p);B=[up(M*y(j),den)for j in range(q)]
 ans=[]
 for w in W:
  h=((w@x).min(0)+191)//192;a=[up(int(z)*M,mass8)for z in h]
  for j in range(1,q):a[j]=min(a[j],a[j-1]+up(M*(cn+y(j-1)-y(j)),den))
  J=[min(rec['J'][8][j],v+B[j])for j,v in enumerate(a)];ans.append(J)
 rec['J']=rec['J'][:8]+ans+rec['J'][9:]
mat['masses']=mat['masses'][:8]+[mass8]*72+mat['masses'][9:]
mat['profiles']=rows[:8]+phases+rows[9:]
assert len(mat['masses'])==len(mat['profiles'])==151
out.write_bytes(gzip.compress(json.dumps(mat,separators=(',',':')).encode(),mtime=0));print('exact new row8 phases',len(phases),'all rows',len(mat['masses']),out)
