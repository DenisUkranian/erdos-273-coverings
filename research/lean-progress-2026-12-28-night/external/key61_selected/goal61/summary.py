from pathlib import Path
import numpy as np,sys,json
x=np.fromfile('grid.bin','<u8').astype('i8')
base=4/35/x
P=[11,13,17,19,23,29]
keys=[61,27,39,23,15,59,63,43,51]
M=sum((x%p==0).astype(int)<<i for i,p in enumerate(P))
Z=np.zeros(len(x),'i8')
tau=np.ones(len(x),'i8')
for j,p in enumerate([2,3,5,7]+P):
 v=x.copy();e=np.zeros_like(x)
 while True:
  i=np.flatnonzero(v%p==0);v[i]//=p;e[i]+=1
  if not len(i):break
 tau*=1+e
 if j<3:Z=Z*(4-j)+np.minimum(e,3-j)
H=np.fromfile('heights.bin','<u2').astype('i8')
