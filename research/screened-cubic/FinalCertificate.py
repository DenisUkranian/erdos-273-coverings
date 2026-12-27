"""Exact, directed-integer certificate for EP273's smaller finite test.

Run with both scales (python3 FinalCertificate.py [decimal|binary]).
PrimeCounts.tsv: PrimeCount.cpp and PrimeCountIndependent.cpp agree through 2^33.
SmoothSieveMoment.tsv: two independent algorithms agree on every entry.
"""
from fractions import Fraction as F
from math import isqrt,prod
from pathlib import Path
import sys
S=2**128 if len(sys.argv)>1 and sys.argv[1]=='binary' else 10**32
QEXP=29;END=33
Q=2**QEXP
LIMIT=2**20
def up(n,d):
    assert n>=0 and d>0
    return (n+d-1)//d

def power(a,k):
    r=S
    while k:
        if k&1:r=up(r*a,S)
        a=up(a*a,S);k//=2
    return r

def factor(p,a,b):
    return S+up(S*a*(7*p*p-2*p+1),b*(p-1)**3)
def rankin(p,a,b):
    y=S**8*p**7;r=isqrt(isqrt(isqrt(y)))
    assert r**8<=y<(r+1)**8
    return S+up(S*S*a,b*(r-S))
def cap(p,u):
    if u:return 1,1
    if p<=16384:return (20 if p<=7 else 36 if p<=13 else 34 if p<=19 else 37 if p==23 else 40),20
    j=p.bit_length()-1
    a=2**(2*j-26)
    assert 40000000*(a+1)<p*(p-1)
    return a+1,a

P=(2,3,5,7);A=(30,18,12,10)
D=prod(p**(a+1) for p,a in zip(P,A))
W=[[ (p-1)*p**(a-e) for e in range(a+1)] for p,a in zip(P,A)]
ms=box=nrows=0
for line in Path("SmoothSieveMoment.tsv").read_text().splitlines():
    *e,h=map(int,line.split())
    assert tuple(e)==(nrows//(19*13*11),(nrows//(13*11))%19,(nrows//11)%13,nrows%11)
    weight=prod(W[i][v] for i,v in enumerate(e));t=prod(v+1 for v in e)
    assert 0<=h<=t
    ms+=weight*h**3;box+=weight*t**3;nrows+=1
assert nrows==prod(a+1 for a in A)
total=prod(F(p*(p*p+4*p+1),(p-1)**3) for p in P)
rho=(F(ms-box,D)+total)/total
assert rho < F(3411,10000)
print("Sieve ratio <", F(3411,10000),"exact upper",rho,"tuples",nrows)

s=bytearray(b'\1')*(LIMIT+1);s[:2]=b'\0\0'
for p in range(2,isqrt(LIMIT)+1):
    if s[p]:s[p*p::p]=bytes((LIMIT-p*p)//p+1)
assert sum(s)==82025
rows=[]
prev=82025
for line in Path("PrimeCounts.tsv").read_text().splitlines():
    j,k,l,r,c,p=map(int,line.split())
    if j>=END:break
    i=len(rows);n=2**j
    assert j==20+i//16 and k==1+i%16 and l==n+n*(k-1)//16+1 and r==n+n*k//16 and p-prev==c>0
    prev=p;rows.append((j,k,l,r,c,p))
assert len(rows)==(END-20)*16
assert prev==393615806 # pi(2^33): independently reproduced

for u in (True,False):
    w,h=S//2,S
    for p in range(2,LIMIT+1):
        if s[p]:
            a,b=cap(p,u);w=up(w*factor(p,a,b),S);h=up(h*rankin(p,a,b),S)
    for j,k,l,r,c,p in rows:
        if j>=QEXP:break
        a,b=cap(l,u)
        w=up(w*power(factor(l,a,b),c),S)
        h=up(h*power(rankin(l,a,b),c),S)
    print('Uniform' if u else 'Counting','W3,H',up(w,S),up(h,S))
    loss=0
    for j,k,l,r,c,p in rows:
        if j<QEXP:continue
        w=up(w*power(factor(l,2,1),c),S)
        loss+=up(32*c*w,27*(l-1)**3)
    # Every later block has W growth <=2, since log growth <=56*n/(3*j*(n-3))<3/5.
    j=END;n=2**j
    assert 5*56*n < 9*j*(n-3)
    loss+=up(8*256*w,81*j*n*n)
    # All mass losses have same uniform smooth sieve factor.
    tail=up(10**15*loss*3411,S*10000)
    for B in (360,368,384):
        size=up(10**15*h,S*2**(B//8))
        print('B',B,'tail',tail,'size',size,'total',tail+size)
        assert tail+size < (486928 if u else 664689980)
