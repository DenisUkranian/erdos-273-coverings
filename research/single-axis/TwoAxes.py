"""Two independent coordinates above seven. All computations use fractions."""
from fractions import Fraction as F
from itertools import combinations
from math import isqrt

if not __debug__: raise RuntimeError('Enable assertions')
small=(2,3,5,7)
def smooth(h):
    a=[1]
    for p in small:
        for x in a:
            if x*p<=h:a.append(x*p)
    return sorted(a)

def passes(m):
    n=m+1
    return all(n==p or n%p for p in range(3,98,2)) and pow(2,m,n)==1

def powers(p,h):
    a=p
    while a<=h:
        yield a
        a*=p

def phi(p):
    return F(35,16*(p-1))

def cap(p):
    return F(196 if p==11 else 171 if p==13 else 180,100) if p<101 else F(1)

def pure(p,base):
    c=cap(p)
    volume=phi(p)
    loads={}
    for t in base:
        v=F(0)
        for j in range(1,5):
            u=p**j
            if passes(2*t*u):v+=F(1,u)
            else:volume-=F(1,2*t*u)
        loads[t]=v
    for s in small:
        for t in base:
            if t%s==0:loads[t]+=loads[t//s]
    return c*volume-F(4,35)*sum(min(c*v,c-1)/t for t,v in loads.items())

def mixed(p,q,base,h):
    volume=phi(p)/(q-1)
    for u in powers(p,p*h):
        for v in powers(q,q*h):
            for t in base:
                m=2*u*v*t
                if m>2*p*q*h:break
                if not passes(m):volume-=F(1,m)
    return cap(p)*cap(q)*volume


def ceil(x):
    return -(-x.numerator//x.denominator)

def run():
    h=3000000
    primes=[p for p in range(11,101) if all(p%d for d in range(2,isqrt(p)+1))]
    assert len(primes)==21
    short=smooth(10000)
    long=smooth(h)
    assert (len(short),len(long))==(338,1649)
    a={p:pure(p,long if p<=13 else short) for p in primes}
    u=F(88506643,1764000000)
    unscaled=F(1,8000)
    def test(p,q,x,y,z):
        factor=cap(p)*cap(q)
        entries=[ceil(v*10**12)for v in (x,y,z)]
        if (p,q)==(11,13):
            assert entries==[20535673997,14198109172,15017877754] and factor==F(33516,10000)
        else:
            assert sum(entries)<=49000000000 and factor<=F(35280,10000)
        slack=u-unscaled*factor-F(sum(entries),10**12)
        assert slack>0
        return ceil(-slack*10**12)*-1,p,q,*entries,int(factor*10000)
    rows=[]
    selected=[]
    for p,q in combinations(primes,2):
        c=cap(p)*cap(q)
        b=c*phi(p)/(q-1)
        if a[p]+a[q]+b>=F(49,1000):
            selected.append((p,q))
            b=mixed(p,q,long,h) if q==13 else mixed(p,q,short,10000)
        rows.append(test(p,q,a[p],a[q],b))
    print('Mixed sieves',selected)
    print('Both below 101',len(rows),min(rows))
    rows2=[test(p,101,a[p],phi(101),cap(p)*phi(p)/100) for p in primes]
    print('One below 101',len(rows2),min(rows2))
    other=test(101,101,phi(101),phi(101),phi(101)/100)
    print('Both at least 101',other)
    print('Minimum slack times 1e12, rounded down',min(rows+rows2+[other])[0])

if __name__=='__main__':
    run()
