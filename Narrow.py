"""Recover the initial credits and the third moments on the archived leaves."""
from pathlib import Path
from fractions import Fraction
from functools import lru_cache
from bisect import bisect_right
from math import isqrt
import sys
import ThirteenCheck as core
from SplitCheck import compressed,extended,special,orders
from density import representatives
from TenCheck import N,S,ceiling,factor

orders=orders+[(0,1,2,3,4,5,6),(6,5,3,2,4,1,0),(6,4,5,1,2,3,0),
               (6,3,5,2,4,1,0),(1,4,2,5,3,6,0),(3,5,2,6,4,1,0)]
smooth=[2,3,5,7]
base={i:96200 if i==5512 else 97000 if i in special else 98400 for i in extended}
primes=[11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109]
@lru_cache(None)
def masks():
    rows=list(representatives())
    assert len(rows)==13700
    return {i:[compressed(list(map(int, rows[i].split()[2:])),z) for z in orders]
            for i in extended}

@lru_cache(None)
def rebate(active):
    core.ps=smooth+list(active)
    core.local_caps=[100]*4+list(core.caps)
    t=core.credits(len(active)+3,10**6)
    return {i:max(int(10**12*sum(c[g]*t[g] for g in t)) for c in row)
            for i,row in masks().items()}

def guarantee(active):
    row=[rebate(tuple(active[:j+1])) for j in range(min(8,len(active)))]
    return min([10**11]+[10**6*base[i]+sum(t[i] for t in row) for i in extended])

def records(file,k):
    lines=Path(file).read_text().splitlines()
    tag,nodes,leaves,mx,depth,expansions=lines.pop().split()
    depth=int(depth)
    assert tag=='done' and depth==k and len(lines)==int(leaves)
    assert int(nodes)+32==2*len(lines)
    out=[]
    for row in lines:
        tag,*data=row.split()
        cut,price,*p=map(int,data)
        assert tag=='leaf' and 5<=cut<=depth and len(p)<=k
        assert p==[q for q in primes[:cut] if q in p]
        index=sum(1<<(depth-j-1) for j,q in enumerate(primes[:cut]) if q in p)
        ps=(p+primes[cut:])[:k]
        assert len(ps)==k and ps==sorted(set(ps))
        m=Fraction(317)
        for q,c in zip(ps,core.caps[:k],strict=True):
            m*=factor(q,c,100)
        g=guarantee(p)
        out.append((index,1<<(depth-cut),price,ceiling(m),g))
    x=0
    for start,width,*_ in sorted(out):
        assert x==start
        x+=width
    assert x==2**depth and max(r[2] for r in out)==int(mx)
    return sorted(out)


def coefficients():
    assert N==20000000 and S==10**15
    sieve=bytearray([1])*(N+1)
    for p in range(2,isqrt(N)+1):
        if sieve[p]:
            sieve[p*p::p]=bytes(N//p-p+1)
    ps=[q for q in range(11,N+1) if sieve[q]]
    assert ps[:len(primes)]==primes and core.caps==(166,171,174,175,196,197,196,200,208,220,229,232)
    bounds=[1693,2777,5261]
    P=10**27
    v=-(-(5*P)//(N-30030)**2)
    cost={}
    for q in reversed(ps[bisect_right(ps,min(bounds)-1):]):
        if q in bounds:
            cost[q]=v
        y=(q-1)**3
        v+=-(-(343*P)//(243*y))-(-(7*v*(7*q*q-2*q+1))//(4*y))
    for h in bounds:
        unit=10**48
        z,total=unit,0
        for q in ps[bisect_right(ps,h):]:
            y=(q-1)**3
            total+=-(-(343*z)//(243*y))
            z+=-(-(7*z*(7*q*q-2*q+1))//(4*y))
        total+=-(-(5*z)//(N-30030)**2)
        f=-(-(total*P)//unit)
        assert 0<f<=cost[h]
        print('Cutoff',h,'backward',cost[h],'forward',f,flush=True)
    return [(h,cost[h]) for h in bounds]


def check(files):
    here=Path(__file__).parent
    narrow=(here/'Narrow.lean').read_text()
    import re
    for k,((h,c),file) in enumerate(zip(coefficients(),files,strict=True),10):
        data=records(file,k)
        assert len(data)==[56,78,107][k-10]
        old=(here/('Twelve.lean' if k<12 else 'Thirteen.lean')).read_text()
        original=old.split(f'def table{k} : List Cell := [')[1].split(']')[0]
        assert [tuple(map(int,v.split(','))) for v in re.findall('⟨([0-9,]+)⟩',original)]==[
            (a,b,v-(2200000000000 if k==12 and a>=3840 else 0)) for a,b,v,m,g in data]
        decl=f'def data{k} : List Quote := ['
        actual=narrow.split(decl)[1].split(']')[0]
        assert [tuple(map(int,v.split(','))) for v in re.findall('⟨([0-9,]+)⟩',actual)]==data
        assert f'def costs{k} := data{k}.map (net {c})' in narrow
        gap=min((g*1000-v-(m*c+10**12-1)//10**12,a,b,v,m,g) for a,b,v,m,g in data)
        assert gap[0]>0
        print('Rank',k+1,'ceiling',h,'gap and tightest row',*gap,flush=True)
    print('Distinct prefixes',rebate.cache_info().currsize)


if __name__=='__main__':
    if len(sys.argv)!=4:
        raise SystemExit('Usage: python3 Narrow.py ten.log eleven.log twelve.log')
    check(sys.argv[1:])
