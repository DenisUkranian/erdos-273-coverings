from fractions import Fraction as F
from pathlib import Path
from math import isqrt
S=10**15
U=F(481,5000)
def total(file):
    return F(int(Path(file).read_text().splitlines()[-1].split()[-1]),S)
f=total('forest200.log')
c=total('twocore185.log')
b=total('d2law_185.log')
assert f==F(79381777630173,S) and f<U
assert c==F(93777874206202,S) and c<U
assert b==F(85639447489231,S) and b<U
assert total('twocore175.log')<U and total('d2law_175.log')<U
print('Forest upper:',float(f),'reserve:',float(U-f))
print('Two-anchor upper:',float(c),'reserve:',float(U-c))
print('Two-predecessor upper:',float(b),'reserve:',float(U-b))
assert U-b>F(1056,100000)
tail={int(r[0]):F(int(r[3]),S) for line in Path('fulltail.log').read_text().splitlines() if (r:=line.split())}
assert U-b-tail[20]>F(43,10000)
assert U-b-tail[24]>F(846,100000)
# Any modulus containing two distinct primes >=17 has at least two rough
# primes. Three or more cost at most the bound for factors 11,17,19;
# extra factors decrease the price. Two rough primes past 5000 cost
# at most (37/20)^2/5000.
def primes(n):
    return [p for p in range(2,n+1) if all(p%d for d in range(2,isqrt(p)+1))]
ps=primes(5001)
C=F(37,20)
rows=[]
for m in range(4,5001,2):
    if m+1 not in ps:continue
    fac=[p for p in ps if m%p==0 and p>7]
    if sum(p>=17 for p in fac)<2:continue
    cost=F(1,m)
    for p in fac:cost*=C if p<=151 else F(3,2)
    rows.append((cost,m))
rows.sort(reverse=True)
assert [m for _,m in rows[:2]]==[646,1102]
assert max(C**3/(2*11*17*19),C**2/5000)<rows[1][0]
limit=sum(v for v,m in rows[:2])
assert U-b-tail[24]>limit
print('Local reserve through 2^20:',float(U-b-tail[20]))
print('Local reserve through 2^24:',float(U-b-tail[24]))
print('Maximum price of two distinct double-high labels:',float(limit))
print('At least three double-high labels with largest prime <= 2^24.')
print('PASS')
