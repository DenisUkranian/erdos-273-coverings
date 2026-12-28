"""K4 certificate, run from a directory containing verify.py and package/.
The second branch permits arbitrary rank at a small aggregate price."""
import contextlib
import io
import os
import sys
from fractions import Fraction as F
from itertools import product
from math import ceil
from pathlib import Path

assert __debug__ and len(sys.argv) == 1
HERE=Path(__file__).resolve().parent
if not (HERE/'verify.py').exists():HERE=HERE.parents[1]/'release'
sys.path.insert(0,str(HERE))
import verify as w
assert w.M==22775667648587 and w.C==F(256547291,8294400)
knots=[100,106,110,116,124,134,140]
coeff=[7992,85053,7248,1319,1276,874,5177]
B=F(117493,100000)
h=F(7,100)
lo=F(61,100)
def g(x):return sum(F(u,100000)*max(0,F(v,100)-x) for u,v in zip(coeff,knots))
def local():
    K=[F(k,100) for k in knots]
    assert 2*g(lo)>1 and g(0)>1 and lo**2>3*h
    G=[lo]+K
    vals=[]
    for b,c,d in product(G,repeat=3):
        D=c*d-h
        s=b-h*(c+d)/D
        r=h+h*(b*(c+d)-2*h)/D
        assert 0<r<s and D>=lo**2-h
        for a in [r/s]+K:
            vals.append(g(a)+g(b)+g(c)+g(d)+B*max(0,s*a-r))
    print('local',len(vals),'min',min(vals),float(min(vals)),flush=True)
    assert min(vals)>=1
def pure():
    with contextlib.redirect_stdout(io.StringIO()):
        masses=w.improve(w.increase())
        tab=w.calc(w.phaseprices())
    assert len(masses)==80 and min(masses)>=w.M
    bills=[[0]*80 for k in knots]
    for q in w.ps:
        if q<31:continue
        if q>65536:break
        c=w.data[q][0] if q<=1531 else 160
        if q<=251:mat=w.matrix(q,c,tab,masses)
        else:f=w.fees(q,c,tab)
        for i,k in enumerate(knots):
            j,d=divmod((k-100)*(q-1),c)
            assert j+1<=q-1
            def chord(a,b):return w.up((c-d)*a+d*b,c)+w.up(c*w.delta,100*(q-1))
            if q<=251:v=[chord(y[j],y[j+1]) for y in mat]
            else:v=[chord(f(j),f(j+1))]*80
            bills[i]=[a+b for a,b in zip(bills[i],v)]
    tau=w.tail([w.V]*3,w.M,0)
    for k,y in zip(knots,bills):
        factor=F(4,27)*F(3,2)**3/(F(3,2)-F(k,100))**2
        assert 0<factor<=50
        for i in range(80):y[i]+=ceil(tau*factor/2)
    result=[w.up(sum(i*j for i,j in zip(v,coeff)),100000) for v in zip(*bills)]
    print('pure max',max(result),'tail',tau,flush=True)
    return masses,result
def pairbound():
    os.chdir(HERE/'package')
    with contextlib.redirect_stdout(io.StringIO()):
        import full as z
    os.chdir(HERE)
    assert all(z.cap(q)==c for q,(c,_) in w.data.items())
    cost=z.charges[7]-sum(z.prices(v,7,z.big) for S,v in z.catalog if len(S)>=3)
    assert cost==2083351595351
    print('pair net',cost,flush=True)
    return cost
def main():
    local()
    cost=pairbound()
    masses,pures=pure()
    mixed=[ceil(B*cost*w.M/m) for m in masses]
    charges=[x+y for x,y in zip(pures,mixed)]
    i=charges.index(max(charges))
    print('worst',i,'mass',masses[i],'pure',pures[i],'mixed',mixed[i],'total',charges[i])
    gap=w.M-max(charges)
    c0,d0=F(77,100),F(85,100)
    assert 3*g(c0)>1 and 4*g(d0)>1
    assert sorted(F(c,100*q) for q,(c,_) in w.data.items())[-4:]==[F(223,4300),F(223,4100),F(218,3700),F(212,3100)]
    assert F(160,100*1531)<F(223,4300)
    w3=F(212,3100)*F(218,3700)*F(223,4100)
    w4=w3*F(223,4300)
    for epsilon in [F(0),F(1,500),F(3,1000),F(9,2000)]:
        density=int((gap-w.M*epsilon)/((1-epsilon)*w.C))
        assert density>0
        extra=epsilon/B*(c0*d0-h)/d0
        print('slack',epsilon,'gap',gap-w.M*epsilon,'ordinary',density,'extra',extra,'counts',int(extra/w3),int(extra*d0/w4))
    print('PASS')
if __name__=='__main__':main()
