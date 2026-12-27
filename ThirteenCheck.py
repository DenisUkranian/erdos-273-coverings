"""Tail and interval checks for the thirteenth prime."""
from bisect import bisect_right
from fractions import Fraction
from math import isqrt
from pathlib import Path
import sys
from TenCheck import N,S,ceiling,factor,wheel
from density import representatives
from SplitCheck import special,compressed
from math import gcd
from fractions import Fraction as F

if not __debug__: raise RuntimeError('Enable assertions')
H = 17200
caps = (166,171,174,175,196,197,196,200,208,220,229,232)
regular,discount = 96150000000000,98350000000000


def bounds():
    sieve=bytearray([1])*(N+1)
    for p in range(2,isqrt(N)+1):
        if sieve[p]:
            sieve[p*p::p]=bytes(N//p-p+1)
    primes=[q for q in range(11,N+1) if sieve[q]]
    k=bisect_right(primes,H)
    w=Fraction(317)
    for q,c in zip(primes,caps):
        w*=factor(q,c,100)
    assert ceiling(w)==95077
    P=10**27
    v=-(-(5*P)//(N-30030)**2)
    for q in reversed(primes[k:]):
        y=(q-1)**3
        v+=-(-(343*P)//(243*y))-(-(7*v*(7*q*q-2*q+1))//(4*y))
    late=-(-(v*ceiling(w)*S)//P)
    R=10**36
    z=ceiling(w*R)
    total=0
    for q in primes[k:]:
        y=(q-1)**3
        total+=-(-(343*z)//(243*y))
        z+=-(-(7*z*(7*q*q-2*q+1))//(4*y))
    total+=-(-(5*z)//(N-30030)**2)
    small=-(-(total*S)//R)
    assert (primes[k],late,small,1+sum(q-1 for q in primes[:13]))==(17203,49867709244,49867417252,411)
    assert late<50000000000
    print('Bound',H,'first',primes[k],'tail',late,'forward',small,'gap',50000000000-late)
    print('Incidence',sum(q-1 for q in primes[:13])+1)
    return primes


local_caps = [100,100,100,100,166,171,174,175]
ps = [2,3,5,7,11,13,17,19]
keys = [g for g in range(1,361) if 360%g==0]

def credits(j,limit,bucket=360):
    q=ps[j]
    den=q**4
    # Every included successor passes all trial divisions through 97
    # and the base-two test in the early price. No primality assertion
    # for a pseudoprime is needed.
    tests=[p for p in range(2,98) if all(p%i for i in range(2,isqrt(p)+1))]
    w={1:F(1,2)}
    for p,c in zip(ps[:j],local_caps[:j],strict=True):
        for b,u in list(w.items()):
            w[b] = u * F(100*p-c,100*p)
            n=b*p
            while n<=limit:
                w[n] = u * F(c*(p-1)*b,100*n*p)
                n*=p
    tot={g:F(0) for g in range(1,bucket+1) if bucket%g==0}
    price={}
    for n in w:
        v=0
        for k in (q,q*q,q**3,q**4):
            h=2*n*k+1
            if all(h==p or h%p!=0 for p in tests) and pow(2,h-1,h)==1:
                v+=den//k
        price[n]=v
    order=sorted(w)
    for p in ps[:j]:
        for n in order:
            if n%p==0:
                price[n]+=price[n//p]
    for n,v in price.items():
        tot[gcd(n,bucket)] += w[n] * F(max(0,local_caps[j]*v-(local_caps[j]-100)*den),100*den)
    return tot

def check(limit):
    selected={k:compressed(list(map(int,r.split()[2:]))) for k,r in enumerate(representatives()) if k in special}
    tables=[credits(j,limit) for j in range(4,8)]
    for k,c in selected.items():
        vals=[int(10**12*sum(c[g]*t[g] for g in keys)) for t in tables]
        base = 96200 if k==5512 else 97000
        assert base*10**6+sum(vals)>=98400*10**6
        print(k,*vals,sum(vals),flush=True)
    assert set(selected)==set(special)


def verify(filename,primes):
    lines=Path(filename).read_text().splitlines()
    tag,*data=lines.pop().split()
    nodes,leaves,largest,depth,expansions=map(int,data)
    assert tag=='done' and len(lines)==leaves and nodes+32==leaves*2
    assert (leaves,largest,depth)==(107,98345150143362,12)
    cells=[]
    for line in lines:
        tag,*data=line.split()
        cut,v,*active=map(int,data)
        assert tag=='leaf' and 5<=cut<=depth
        assert len(active)<=12 and active==[p for p in primes[:cut] if p in active]
        boosted=active[:4]==[11,13,17,19]
        assert 0<=v<=(discount if boosted else regular)
        code=0
        for p in primes[:cut]:
            code=2*code+(p in active)
        width=2**(depth-cut)
        price=v-(discount-regular if boosted else 0)
        assert 0<=price<=regular
        cells.append((code*width,width,price,v,boosted))
    assert max(x[3] for x in cells)==largest
    start=0
    items=[]
    for x,w,y,_,boosted in sorted(cells):
        assert x==start and boosted==(x>=3840)
        start+=w
        items.append(f'⟨{x},{w},{y}⟩')
    assert start==4096
    print('Leaves',leaves,'boosted',sum(a[4] for a in cells),
          'raw maximum',largest,'adjusted maximum',max(a[2] for a in cells))
    table='def table12 : List Cell := [\n  '+',\n  '.join(items)+']'
    assert table in Path(__file__).with_name('Thirteen.lean').read_text()


if __name__=='__main__':
    if len(sys.argv)!=2:
        raise SystemExit('Usage: python3 ThirteenCheck.py twelve.log')
    check(10**6)
    verify(sys.argv[1],bounds())
    wheel()
    print('PASS')
