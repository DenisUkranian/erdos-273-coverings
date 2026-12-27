"""Regenerate the joint 0.1 bound from the smooth masks and four prime prices."""
from collections import Counter
from math import gcd
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from density import representatives, search
from SplitCheck import orders, extended
from ThirteenCheck import credits

if not __debug__:
    raise RuntimeError('Enable assertions')

base_orders = orders + [(0,1,2,3,4,5,6),(6,5,3,2,4,1,0),(6,4,5,1,2,3,0),
                        (6,3,5,2,4,1,0),(1,4,2,5,3,6,0),(3,5,2,6,4,1,0)]
orders8 = [v[:j]+(7,)+v[j:] for v in base_orders for j in (0,3,7)]


def prices(dest):
    tables = [credits(j,10**6,2520) for j in range(4,8)]
    keys = [gcd(x,2520) for x in range(2520)]
    freq = Counter(keys)
    assert len(orders8) == len(set(orders8)) == 24
    with dest.open('w') as f:
        for v in orders8:
            print(*v,file=f)
        for g in keys:
            print(*(int(v[g]*10**15)//freq[g] for v in tables),file=f)


def check(work):
    rows = list(representatives())
    assert len(rows) == 13700
    (work/'K').mkdir()
    (work/'K'/'inst').write_text('\n'.join(rows)+'\n')
    todo = search(work,26,1260,list(range(len(rows))),100000,6000)
    assert todo == extended
    prices(work/'prices')
    exe = work/'check'
    run(['g++','-O3','-std=c++17','-DGM=2520','-DMASK5040',
         str(Path(__file__).resolve().with_name('Grid44.cpp')),'-o',str(exe)],check=True)
    r = run([str(exe),'300000','44','100000'],cwd=work,text=True,
            input=''.join(f'{i}\n' for i in todo),stdout=-1,check=True)
    count = 0
    for x,line in zip(todo,r.stdout.splitlines(),strict=True):
        i,ok,n,e = map(int,line.split())
        assert i == x and ok == 1 and 0 < n == e+1 <= 300000
        print('Root',i,'vertices',n)
        count += n
    assert count == 290502
    print('PASS',len(rows),'roots. Joint bound 1/10.')


if __name__=='__main__':
    with TemporaryDirectory() as d:
        check(Path(d))
