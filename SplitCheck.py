"""Recompute the mask-specific counting comparison for all 13,700 roots."""
from collections import Counter
from fractions import Fraction as F
from math import gcd
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import sys

from density import initial, representatives, search

if not __debug__:
    raise RuntimeError("Enable assertions")

special = [5512,5614,5619,5624,5625,8815,8816,8939,10826,10831]
extended = [5191,5197,5203,5510,5512,5614,5619,5624,5625,8713,8746,8747,
            8815,8816,8933,8938,8939,8955,10826,10831]
orders = [(6,5,4,3,2,1,0),(3,2,1,5,4,6,0)]
scale = 10**14
fee = 80000000
first = (11,13,17,19,23,29,31,37)


def compressed(row,order=tuple(reversed(range(7)))):
    # Coordinates include parity, the three remaining binary digits,
    # two ternary digits and the quinary digit.
    allowed=set()
    for x in range(720):
        if all(x%m!=r for m,r in zip(initial,row,strict=True)):
            allowed.add((x%2,x//2%2,x//4%2,x//8%2,x%3,x//3%3,x%5))
    for j in order:
        counts=Counter(v[:j]+v[j+1:] for v in allowed)
        moved={v[:j]+(t,)+v[j:] for v,c in counts.items() for t in range(c)}
        assert len(moved)==len(allowed)
        allowed=moved
    allparts=Counter(gcd(x,360) for x in range(360))
    holes=Counter(gcd(x,360) for x in range(360) if
                  (0,x%2,x//2%2,x//4%2,2*x%3,2*x//3%3,2*x%5) not in allowed)
    return {g:F(holes[g],allparts[g]) for g in sorted(allparts)}


def grids(work, rows):
    (work / 'K').mkdir()
    (work / 'K' / 'inst').write_text('\n'.join(rows)+'\n')
    for bound, expected in [(100000,extended),(98400,special)]:
        assert search(work,26,1260,list(range(len(rows))),bound,6000) == expected


def make_input(rows):
    out = []
    for k in extended:
        row = list(map(int,rows[k].split()[2:]))
        for j,order in enumerate(orders):
            c = compressed(row,order)
            assert sorted(c) == [g for g in range(1,361) if 360%g==0]
            assert all((96*v).denominator == 1 for v in c.values())
            out.append(' '.join(map(str,[2*k+j]+[int(96*c[g]) for g in sorted(c)])))
    return '\n'.join(out)+'\n'


def verify(uniform, masked):
    total = 0
    prefix = {}
    last = 7
    for line in uniform.splitlines()[:-2]:
        q,z,w = map(int,line.split())
        assert q > last and z > 0 and total+z == w
        total,last = w,q
        prefix[q] = w
    assert uniform.splitlines()[-2] == f'excess {total} scale {scale} fee {fee}'
    assert prefix[37] == 8060723751804 and total == 8454954801466
    print('Unrestricted bill',total,'part above 37',total-prefix[37])
    values = []
    for line in masked.splitlines():
        k,*costs,s = map(int,line.split())
        assert len(costs) == len(first) and min(costs) >= 0 and sum(costs)==s
        values.append((k,s+total-prefix[37]))
    assert [k for k,v in values] == [2*i+j for i in extended for j in range(2)]
    table = [(100000,total)]
    for i,k in enumerate(extended):
        u = 96200 if k==5512 else 97000 if k in special else 98400
        bill = min(values[2*i][1],values[2*i+1][1])
        table.append((u,bill))
        print('Root',k,'lower',u,'upper',bill)
    minima = {}
    for u,bill in table:
        minima[u] = max(minima.get(u,0),bill)
    print('Maximum bills',sorted(minima.items()))
    g = min(10**8*u-bill for u,bill in table)
    assert g == 1457491508913
    gap = g*10 - 18218*fee*10 - 183268759 - 33834621
    assert gap == 297985750 > 0
    print('Conditional on the initial density and cutoff bounds, the minimum count is 18219.')
    print('Minimum surplus in units of 1e-15',gap)


def main():
    rows = list(representatives())
    assert len(rows) == 13700
    data = make_input(rows)
    if len(sys.argv)==3:
        verify(*(Path(s).read_text() for s in sys.argv[1:]))
        print('Checked recorded outputs only.')
        return
    if len(sys.argv)!=1:
        raise SystemExit('Usage: python3 SplitCheck.py [uniform.log masked.log]')
    with TemporaryDirectory() as d:
        work = Path(d)
        grids(work,rows)
        exe = work / 'fees'
        results = []
        for options in [[],['-DMASKED']]:
            run(['g++','-O3','-std=c++17','-fsanitize=undefined',
                 '-fno-sanitize-recover=all',*options,str(Path(__file__).with_name('SplitFee.cpp')),
                 '-o',str(exe)],check=True)
            results.append(run([str(exe)],input=data if options else '',
                               stdout=-1,text=True,check=True).stdout)
        verify(*results)
        print('PASS')


if __name__=='__main__':
    main()
