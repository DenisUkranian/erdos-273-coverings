#!/usr/bin/env python3
"""Exact row-coherent K* mixed + pure increment composition."""
import sys,json,gzip
from pathlib import Path
from fractions import Fraction as F
from math import ceil
D=Path(sys.argv.pop(1)).resolve();source=Path(sys.argv.pop(1)).resolve()
sys.path.insert(0,str(Path.cwd()));from external import *
mat=json.loads(gzip.decompress((Path(__import__('os').environ.get('PAIR_PURE_MATRIX',str(D/'pure_matrix_fast.json.gz')))).read_bytes()));M=mat['M'];assert M==22775667648587
S=10**15
raw=source.read_text().splitlines();states={}
for line in raw:
 if line.startswith("d "):
  _,q,j,w0,num,den=line.split();states.setdefault(int(q),[]).append((int(j),int(w0),F(int(num),int(den))))
lines=[line for line in raw if not line.startswith("d ")];_,K,N,Lo,Hi=lines[-1].split();K,N,Lo,Hi=map(int,(K,N,Lo,Hi));assert 0<=Lo<=Hi
mixed=up(M*Hi,S)
data,w,s,d1=getdata(__import__('os').environ.get('PAIR_REFINED_HIST','multi.log'));qs=[q for q in ps if 31<=q<=65536];assert len(lines)==len(qs)+1
assert sorted(int(line.split()[1])for line in lines[:-1])==qs
# Full pure increments on the earlier grid. For each q, lower mixture of
# variable-price hinges, remaining weight exactly charged c*P; no truncation.
rows=[0]*len(mat["masses"]);common=0;caps={}
# H=17 top-M layer bound, including full inner grid first-moment complement.
def hv(q,cn,j):
 p=q-1;y=max(0,(cn-100)*p-cn*j);g=max(0,17*cn-y);y=max(y,17*cn)
 k=min(len(w)-1,y//cn+1)
 z=up(g*M*U+(cn*s[k]-y*w[k])*L,100*p*U)
 assert cn*s[k]-y*w[k]>=0
 return z
for line in lines[:-1]:
 a=line.split();assert a[0]=='q';q,cn,cd,shift,total,n=map(int,a[1:7]);assert cn>cd and 0<=total<=S;cap=F(cn,cd);caps[q]=cap;bc=data[q][0]if q<=1531 else 160;assert cap==F(bc*(q-1),100*(q-1)+bc*shift);ratio=cap/F(bc,100)
 pr=list(zip(map(int,a[7::2]),map(int,a[8::2])));assert len(pr)==n and sum(b for _,b in pr)==total
 assert all(0<=j and cn*j<(cn-cd)*(q-1) and b>0 for j,b in pr)
 if q in states:
  from collections import defaultdict
  weights=defaultdict(int);c=F(cn,cd);theta=1-1/c;p=q-1
  def kval(z,d):
   h=max(0,c-1-c*z);b=c if z>=theta else 1/(1-z)
   return max(0,c*z-c+1)+max(b*d,c*d-h)
  for j,wt,Delta in states[q]:
   z=F(j,p);assert z<theta
   js=list(range(int(theta*p),j-1,-1));knots=[F(0)]+[theta-F(t,p)for t in js if theta-F(t,p)>0]
   js=[t for t in js if theta-F(t,p)>0]
   assert len(js)==len(knots)-1 and len(js)>0 and knots[-1]==theta-z
   base=kval(z,Delta);Y=[kval(z+a,Delta)-base for a in knots]
   sl=[(b-a)/(v-u)for a,b,u,v in zip(Y,Y[1:],knots,knots[1:])]+[c]
   assert all(0<=a<=b<=c for a,b in zip(sl,sl[1:]))
   for s0,s1,t0 in zip(sl,sl[1:],js):
    b=int(F(wt)*(s1-s0)/c);assert 0<=b<=wt
    weights[t0]+=b
  new=sum(weights.values());assert 0<=new<=S
  # choose cheaper of independently rigorous derivative or exact secant later;
  # the secant is tighter pointwise; all discarded weight pays cP.
  pr=list(weights.items());total=new
 pr.append((q-1,S-total));assert sum(b for _,b in pr)==S
 p=q-1;extra=ceil(cap*d1/p)
 pr=[(min(p,j+shift),b)for j,b in pr]
 hs={j:hv(q,bc,j)for j,b in pr if b}
 if q<=251:
  rec=mat['rows'][str(q)];assert rec['c100']==bc
  J=rec['J'];base=[up(M*max(0,bc*j-(bc-100)*p),100*p) for j in range(q)]
  for i,val in enumerate(J):
   # Exact original matrix decomposition J=a+ceil(base), not subtraction
   # of an unrelated upper cost. Both a and hv are valid represented bounds.
   add=0
   for j,b in pr:
    if b:
     v=val[j]-base[j];assert v>=0;add+=b*min(v,hs[j])
   rows[i]+=ceil(ratio*F(add,S))+extra
 elif q<=1531:
  c,a=data[q];assert c==bc and len(a)==q
  y=lambda h:max(0,bc*h-(bc-100)*p)
  for j in range(1,q):a[j]=min(a[j],a[j-1]+up(M*(bc+y(j-1)-y(j)),100*p))
  common+=ceil(ratio*F(sum(b*min(a[j],hs[j])for j,b in pr if b),S))+extra
 else:
  assert bc==160
  common+=ceil(ratio*F(sum(b*hs[j]for j,b in pr if b),S))+extra
 if q in [31,37,43,67,251,1021,1531,65521]:print('pure descending at',q,'common',common,'rowMax',max(rows),flush=True)
# Complete pure-bearing cubic suffix q>65536, mixed-only terminal already
# includes precisely the K^3*T^3 cubic term. Full cap m1,m2 law; no double
# counting of mixed-only tail, no finite modulus cutoff.
m=[V,V]
for q in qs:
 c=caps[q]
 for j in [1,2]:m[j-1]=ceil(m[j-1]*(1+c*shape(q,j)))
# B_j are full unbounded inner tau moments, conservative for all H gates.
Ktail=K+int(__import__("os").environ.get("PAIR_LHIGH_TAIL","0"))
g=ceil(L*(B[2]+3*Ktail*F(m[0],V)*B[1]+3*Ktail*Ktail*F(m[1],V)*B[0]))
T=0
for q in ps:
 if q<=65536:continue
 T+=up(2000000*g,(q-1)**3);g+=up(3*g*(7*q*q-2*q+1),2*(q-1)**3)
j=23;r=F(64*j,64*j-22)**64;assert r<4
suffix=up(T,10**6)+ceil(4*g*r/((1-r/4)*j*2**(2*j)))
sf=__import__('os').environ.get('PAIR_RANK_PURE_SUFFIX')
if sf:
 z=int(next(l.split()[1]for l in Path(sf).read_text().splitlines()if l.startswith('SUFFIX ')));suffix=min(suffix,z)
print('K',K,'N',N,'mixed interval',Lo,Hi,'mixed',mixed,'prefix pure max',max(rows),'row',rows.index(max(rows)),'common pure',common,'pure suffix',suffix)
print("base row totals",*[mixed+x+common+suffix for x in rows])
whole=mixed+max(rows)+common+suffix;print('FINAL',whole,'gap',M-whole,'ordinary density lower bound',int(F(M-whole,1)/C))
