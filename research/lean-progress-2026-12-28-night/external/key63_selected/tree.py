"""Certificate for arbitrary subcubic forests on the exterior primes."""
import os,sys,io,contextlib
from pathlib import Path
from fractions import Fraction as F
from math import ceil
import numpy as np
assert __debug__ and len(sys.argv)==1
here=Path(__file__).resolve().parent
src=here if (here/'package').is_dir() else (here/'release').resolve()
os.chdir(src)
sys.path.insert(0,str(src))
sys.path.insert(0,str(src/'package'))
from improved import improve
from proof import increase,calc,phaseprices,fees,matrix,data,M,C,delta,ps,tail,V,up,L
assert M==22775667648587 and C==F(256547291,8294400)
knots=list(range(100,145,4))
coeff=[51203,971193,6699,5937,5287,4728,4245,3826,3460,3139,4775,42911]
assert len(coeff)==len(knots)
scale=F(1003,10**9)
K=1184209*scale
h=F(7,100)
def pure_cost():
    with contextlib.redirect_stdout(io.StringIO()):
        masses=improve(increase())
        tab=calc(phaseprices())
    assert min(masses)>=M and len(masses)==80
    bills=[[0]*80 for t in knots]
    for q in ps:
        if q<31:continue
        if q>65536:break
        c=data[q][0] if q<=1531 else 160
        if q<=251:mat=matrix(q,c,tab,masses)
        else:f=fees(q,c,tab)
        for l,t in enumerate(knots):
            j,d=divmod((t-100)*(q-1),c)
            assert j+1<=q-1
            def chord(a,b):
                return up((c-d)*a+d*b,c)+up(c*delta,100*(q-1))
            if q<=251:vec=[chord(y[j],y[j+1]) for y in mat]
            else:vec=[chord(f(j),f(j+1))]*80
            bills[l]=[a+b for a,b in zip(bills[l],vec)]
    tail0=tail([V]*3,M,0)
    for i,t in enumerate(knots):
        factor=ceil(F(1,4)/F(150-t,100)**2)
        assert F(4,27)*F(3,2)**3/F(150-t,100)**2 <= 2*factor
        bills[i]=[b+factor*tail0 for b in bills[i]]
    price=[ceil(scale*sum(k*y for k,y in zip(coeff,row))) for row in zip(*bills)]
    print('pure',max(price),'row',price.index(max(price)),'envelopes',[max(v) for v in bills],flush=True)
    return max(price)

def mixed_cost():
    os.chdir(src/'package')
    with contextlib.redirect_stdout(io.StringIO()):
        import full as z
    os.chdir(src)
    assert all(z.cap(q)==c for q,(c,_) in data.items())
    pair=z.charges[7]-sum(z.prices(v,7,z.big) for S,v in z.catalog if len(S)>=3)
    assert pair==2083351595351
    print('pair',pair,'scaled',ceil(K*pair),flush=True)
    return ceil(K*pair)

def integral():
    cost=pure_cost()+mixed_cost()
    print('total',cost,'margin',M-cost,'ordinary density units',int((M-cost)/C),flush=True)
    assert M>cost

def local():
    N,D=4096,10**8
    assert 100*D**2<2**63 and h*D**2==int(h*D**2)
    H=int(h*D**2)
    partial=[]
    slope=wt=0
    for t,k in reversed(list(zip(knots,coeff))):
        slope+=k
        wt+=k*t
        partial.append((F(wt,100*slope),1/(scale*slope)))
    a=np.array([max(int(D*(u-v*F(i+1,N))) for u,v in partial) for i in range(N)],dtype='i8')
    assert min(a)>0 and max(a)<2*D and np.all(a[1:]<=a[:-1])
    def con(x,y):
        assert max(abs(x))<5*D and max(abs(y))<5*D
        return np.array([np.max(x[:j+1]+y[j::-1]) for j in range(N)],dtype='i8')
    u=np.zeros(N,dtype='i8')
    for step in range(100):
        den=-con(-a,con(u,u))
        assert min(den)>0 and max(den)<=2*D
        w=(H+den-1)//den
        if np.all(w<=u):break
        u=np.maximum(u,w)
    else:raise ValueError('no certificate')
    assert np.all(u[1:]>=u[:-1]) and max(u)<2*D
    assert np.all(den*u>=H)
    # For each total of the two degree budgets, minimize the product.
    product=np.array([np.min(den[:j+1]*den[j::-1]) for j in range(N)],dtype='i8')
    margins=[F(i,N)+K*(F(int(v),D**2)-h)-1 for i,v in enumerate(product)]
    print('states',N,'steps',step,'minimum residual units',min(den),'maximum message units',max(u),
          'minimum inequality margin',min(margins),'at',margins.index(min(margins)),flush=True)
    assert min(margins)>0

if __name__=='__main__':
    local()
    integral()
    print('PASS')
