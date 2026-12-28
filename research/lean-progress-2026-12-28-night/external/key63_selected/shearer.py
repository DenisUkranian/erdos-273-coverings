"""Exact replay of the weighted support criterion, on Fast_UA sources."""
from improved import improve
import contextlib
import io
import os
import sys
from fractions import Fraction as F
from itertools import combinations
from math import ceil, factorial, prod
from pathlib import Path

assert __debug__ and len(sys.argv) == 1
HERE = Path(__file__).resolve().parent
os.chdir(HERE)
sys.path.insert(0, str((HERE / 'package').resolve()))
from proof import increase, calc, phaseprices, fees, matrix, data, M, C, delta, ps, tail, V, up, L

assert M == 22775667648587 and C == F(256547291,8294400) and L == 10**15
Y, R = F(108,100), F(94,100)
def cap(s):
    assert s >= 2
    if s >= 5:
        return F(1, 40000 * 32**(s-5))
    return {2:F(7,100), 3:F(7,400), 4:F(1,1000)}[s]

thresholds = {2:F(7,100), 3:F(16,1000), 4:F(8,10000), 5:F(19,10**6)}
for s,t in thresholds.items():
    assert t <= cap(s) * (R+cap(s))**(s-1)
assert Y-R == 2*cap(2) == 8*cap(3) == 140*cap(4) == 5600*cap(5)

def pure_cost():
    with contextlib.redirect_stdout(io.StringIO()):
        masses=improve(increase())
        tab = calc(phaseprices())
    assert len(masses) == 80 and min(masses) >= M
    bill = [0]*80
    for q in ps:
        if q < 31:
            continue
        if q > 65536:
            break
        c = data[q][0] if q <= 1531 else 160
        j,d = divmod(8*(q-1),c)
        assert j+1 <= q-1
        def chord(a,b):
            return up((c-d)*a + d*b,c) + up(c*delta,100*(q-1))
        if q <= 251:
            mat = matrix(q,c,tab,masses)
            vec = [chord(y[j],y[j+1]) for y in mat]
        else:
            f = fees(q,c,tab)
            vec = [chord(f(j),f(j+1))]*80
        bill = [a+b for a,b in zip(bill,vec)]
    assert F(4,27)*F(3,2)**3/(F(3,2)-Y)**2 < 8
    price = max(bill) + 4*tail([V]*3,M,0)
    print("pure",price,"row",bill.index(max(bill)),flush=True)
    return price

def grid(r, H, book, s, t):
    """Sum the upper-rounded histogram hinge for |S|=s and product r_S."""
    assert r == sorted(r,reverse=True) and r[0]<1
    assert F(3,2*65535)*prod(r[:s-1])*H <= t
    W, A = book
    assert len(W) == len(A) == H+2
    pairs = [(a.numerator,a.denominator) for a in r]
    tn,td = t.numerator,t.denominator
    count = price = 0
    def visit(first, num, den, depth):
        nonlocal count,price
        for j in range(first,len(pairs)):
            a,b = pairs[j]
            if num*a**depth*H*td <= den*b**depth*tn:
                break
            n,d = num*a,den*b
            if depth > 1:
                visit(j+1,n,d,depth-1)
            else:
                i = tn*d//(td*n)+1
                assert 1 <= i <= H
                price += up(n*td*A[i]-tn*d*W[i],d*td*1000)
                count += 1
    visit(0,1,1,s)
    return count,price

def saving3(z):
    assert thresholds[3] == F(16,1000)
    want = {t for t in combinations([p for p in ps if 31<=p<=180000//(31*37)],3)
            if prod(t)<=180000}
    seen = set()
    rows = Path('triple.log').read_text().splitlines()
    assert rows[0] == Path('package/special.log').read_text().splitlines()[0]
    saving = 0
    for row in rows[1:]:
        kind,p,q,r,c,*v = row.split()
        triple = tuple(map(int,(p,q,r)))
        assert kind == 't' and triple in want and triple not in seen
        assert prod(z.cap(k) for k in triple) == int(c)
        assert len(v)==5 and int(v[3])>=0
        saving += int(v[3])
        seen.add(triple)
    assert want == seen and len(seen) == 230
    return saving

def mixed_cost():
    os.chdir(HERE / 'package')
    with contextlib.redirect_stdout(io.StringIO()):
        import full as z
    os.chdir(HERE)
    assert all(z.cap(q)==c for q,(c,_) in data.items())
    assert max(z.H) == 13466 and 0 < z.miss < F(19,100)
    assert z.Q == [p for p in ps if 31<=p<=65536]
    assert z.r == [F(z.cap(p),100*(p-1)) for p in z.Q]
    # Remove the non-pair grid terms only. Keep full.py's whole moment charge.
    pair = z.charges[7] - sum(z.prices(v,7,z.big) for S,v in z.catalog if len(S)>=3)
    assert thresholds[2] == F(7,100)
    total = ceil(pair/(R+cap(2)))
    print('rank 2 net',pair,'scaled',total,flush=True)
    W = 10**55
    e = [W] + [0]*6
    for r in z.r:
        a,b = r.numerator**2, r.denominator**2
        for i in range(6,0,-1):
            e[i] += up(e[i-1]*a,b)
    rest = F(9,4*65535)
    E = [sum(F(e[j-i],W)*rest**i/factorial(i) for i in range(j+1))
         for j in range(7)]
    for s in (3,4,5):
        t = thresholds[s]
        count,base = grid(z.r,max(z.H),z.big,s,t)
        missing = ceil(L*z.miss*E[s]/(4*t))
        saving = saving3(z) if s==3 else 0
        net = base + missing - saving
        assert net > 0
        scaled = ceil(net/(R+cap(s))**(s-1))
        print('rank',s,'count',count,'grid',base,'missing',missing,
              'saving',saving,'net',net,'scaled',scaled,flush=True)
        total += scaled
    U2 = z.miss + F(sum(i*i*w for i,w in z.H.items()),10**18)
    ratio = 32*E[1]/(7*R**2)
    assert U2 < F(57244,1000) and ratio < 1
    high = ceil(L*U2*E[6]/(4*cap(6)*R**10)/(1-ratio))
    print('ranks >=6 scaled',high,flush=True)
    return total+high

if __name__ == '__main__':
    cost = mixed_cost()+pure_cost()
    print('total',cost,'MR',M*R)
    for t in (F(0),F(1,1000),F(2,1000),F(3,1000)):
        g = M*(R-t)-cost
        print('overload',t,'gap',g,'ordinary density units',int(g/(C*(R-t))))
        assert g>0
    print("PASS")
