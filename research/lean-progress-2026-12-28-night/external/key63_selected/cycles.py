"""Exact scalar checks for the graph extension of verify.py."""
from fractions import Fraction as F
from math import isqrt
from verify import g, B, h, T, knots
assert __debug__ and h == F(8,100) and B*T == F(99208*124,10**7)
N = [F(0)] + [F(k,100) for k in knots]
assert N == [F(0),F(1),F(108,100),F(116,100),F(124,100)]
def inverse(v):
    assert 0 <= v <= 1 and g(0)>1 and g(T)==0
    for a,b in zip(N,N[1:]):
        if g(b)<=v:
            y = b-(v-g(b))*(b-a)/(g(a)-g(b))
            assert g(y)==v
            return y

def bound(a):
    w = (a*a-4*h)*10**18
    u = (a-F(isqrt(w.numerator//w.denominator),10**9))/2
    assert 0 < u < a/2 and h <= u*(a-u)
    return u

def minimum(u):
    values = []
    for a in N:
        Y = N[:]
        if a>u:
            t = (a*u+h)/(a-u)
            if 0<t<T:
                Y.append(t)
        for b in Y:
            values.append(g(a)+g(b)+B*T*max(0,a*b-u*(a+b)-h))
    return min(values)

def cases():
    low,mid,high = [],[],[]
    for j in range(1470,3000):
        l,r = F(j,10000),F(j+1,10000)
        if g(r)>=1:
            continue
        s = 1-g(r)
        a,b = inverse(s),inverse(s/2)
        u = bound(a)
        margin = l-u-h/(b-u)-s*r/(B*T*(a-2*u)*(a-u))
        low.append(margin)
    assert inverse(1)>F(147,1000)
    for j in range(30,57):
        l,r = F(j,100),F(j+1,100)
        a = inverse(1-g(r))
        t = bound(a)
        u = h/(l-t)
        assert 0<t<=u<a and h<=u*(a-u)
        mid.append(g(r)+minimum(u)-1)
    for j in range(114,248):
        l,r = F(j,200),F(j+1,200)
        high.append(g(r)+minimum(bound(l))-1)
    for name,rows in zip(('low','middle','high'), (low,mid,high)):
        print(name,len(rows),'minimum margin',min(rows),'lower units per 10^9',int(min(rows)*10**9))
        assert min(rows)>0
    assert minimum(0)>1
    print('PASS')
if __name__=='__main__':
    cases()
