"""Heterogeneous by support rank, exact generic and phase-specific pair curves."""
from pathlib import Path
from fractions import Fraction as F
from math import ceil,isqrt
from bisect import bisect_right
import json
O=Path(__file__).resolve().parent;S=O.parent/'fast_latest'
R=json.loads((S/'rowwise_pure_receipt.json').read_text());M=R['M'];C=F(R['C']);L=10**15
p=[2,3,5,7,11,13,17,19,23,29];cc=[F(1)]*4+[F(v,120)for v in [200,205,209,196,234,235]]
B1=F(1,2)
B2=F(1,2)
for q,c in zip(p,cc):B1*=1+c/(q-1);B2*=1+c*F(3*q-1,(q-1)**2)
pqs={}
for l in (S/'multi.log').read_text().splitlines():
 a=l.split()
 if a[0]=='moments':miss=B2-F(int(a[2]),L)
 if a[0]=='h':pqs[int(a[1])]=int(a[2])
assert 0<miss<F(1,5)
# Generic retained H histogram, plus old special smaller-state histogram.
def hist(vals):
 hs=sorted(vals);ww=[0]*(len(hs)+1);ss=ww.copy()
 for i in range(len(hs)-1,-1,-1):
  z=hs[i];ww[i]=ww[i+1]+vals[z];ss[i]=ss[i+1]+vals[z]*z
 return hs,ww,ss
G=hist(pqs);maxH=max(pqs)
old={};Os={}
for l in (S/'special.log').read_text().splitlines():
 a=l.split()
 if a[0]=='s':old[int(a[1]),int(a[2])]=list(map(int,a[4:]))
 if a[0]=='h':Os[int(a[1])]=int(a[2])
OG=hist(Os)
# Upper cap ratios on all primes.
sv=bytearray(b'\1')*65537;sv[:2]=b'\0\0'
for q in range(2,isqrt(65536)+1):
 if sv[q]:sv[q*q:65537:q]=b'\0'*((65536-q*q)//q+1)
P=[q for q in range(31,65537)if sv[q]]
def cap(q):return 212 if q==31 else 218 if q==37 else 223 if q<=59 else 220 if q<=71 else 215 if q<=89 else 211 if q<=101 else 204 if q<=127 else 196 if q<=157 else 190 if q<=181 else 186 if q<=211 else 182 if q<=251 else 178 if q<=307 else 174 if q<=409 else 171 if q<=503 else 168 if q<=677 else 165 if q<=881 else 163 if q<=1021 else 162 if q<=1217 else 160
# Use integer numerator/denominator weights for generic finite catalogue.
r=[(cap(q),100*(q-1))for q in P]
assert all(r[i][0]*r[i+1][1]>=r[i+1][0]*r[i][1]for i in range(len(r)-1))
# elementary symmetric moments on squared cap-ratios, including all higher primes.
W=10**30;es=[W,0,0,0]
for n,d in r:
 for i in range(3,0,-1):es[i]+=ceil(F(es[i-1]*n*n,d*d))
Z=F(9,4*65535)
E=[sum(F(es[j-i],W)*Z**i/__import__('math').factorial(i)for i in range(j+1))for j in range(4)]
A=E[1];assert A<1
E2=E[2];E3=E[3]/(1-A/4)
# Threshold u represented numerator/1000.
def price(n,d,u,hist):
 hs,ww,ss=hist;i=bisect_right(hs,u*d//(1000*n))
 v=1000*n*ss[i]-u*d*ww[i]
 return max(0,(v+1000000*d-1)//(1000000*d))
def gen(rank,u):
 def walk(first,n,d,k):
  for j in range(first,len(r)):
   nn,dd=n*r[j][0],d*r[j][1]
   if nn*1000*maxH<=u*dd:break
   if k+1>=rank:yield nn,dd
   # recursion even beyond requested rank, only for rank>=3
   if rank>=3 or k+1<rank:yield from walk(j+1,nn,dd,k+1)
 if rank==2:
  for i in range(len(r)):
   n,d=r[i]
   for j in range(i+1,len(r)):
    nn,dd=n*r[j][0],d*r[j][1]
    if nn*1000*maxH<=u*dd:break
    yield nn,dd,P[i],P[j]
 else:yield from walk(0,1,1,0)
trip={}
for u in [5,10,15,20,25,30,40,50]:
 # all ranks>=3; retained contributions above threshold
 assert F(150,100*65535)*F(*r[0])*F(*r[1])*maxH<F(u,1000)
 val=sum(price(n,d,u,G)for n,d in gen(3,u))
 err=ceil(miss*E3*L*250/u);trip[u]=val+err
 print('trip+',u,'total',val+err,flush=True)
