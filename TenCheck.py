"""Independent integer check of the smooth cubic bound and the later primes."""
from fractions import Fraction
from math import gcd, isqrt
from pathlib import Path

if not __debug__:
    raise RuntimeError('Run with assertions enabled')
S = 10**15
Y = 2_000_000_000
N = 20_000_000


def ceiling(x):
    return -(-x.numerator // x.denominator)


def factor(p, a=1, b=1):
    return 1 + Fraction(a*(7*p*p-2*p+1), b*(p-1)**3)


def wheel():
    # Extend a table of factorizations one prime at a time.
    d = [1]
    tau = [1]
    links = []
    base = Fraction(1, 2)
    for p in (2, 3, 5, 7):
        base *= factor(p)
        for i in range(len(d)):
            j = i
            power = p
            e = 1
            while power*d[i] <= Y:
                d.append(power*d[i])
                tau.append((e+1)*tau[i])
                j = len(d)-1
                power *= p
                e += 1
    index = {m:i for i, m in enumerate(d)}
    assert len(d) == len(index) == 5842
    for p in (7, 5, 3, 2):
        links.extend((i, index[m//p]) for i, m in enumerate(d) if m%p == 0)
    assert all(i > j for i, j in links)
    good = [int(gcd(t, 15015) == 1) for t in range(15015)]
    residues = [2*m%15015 for m in d]
    costs = [(x**3, 35*m) for x, m in zip(tau, d)]
    scaled = ceiling(base*S)
    best = (0, 0)
    for t in range(15015):
        if gcd(t, 105) != 1:
            continue
        hits = [good[(r*t+1)%15015] for r in residues]
        for i, j in links:
            hits[i] += hits[j]
        price = scaled - sum(4*S*(b-a**3)//c for (b, c), a in zip(costs, hits))
        best = max(best, (price, t))
    print('wheel', scaled, *best, flush=True)
    assert best[0] == 316684279506667367 < 317*S


def suffix():
    sieve = bytearray([1])*(N+1)
    for p in range(2, isqrt(N)+1):
        if sieve[p]:
            sieve[p*p::p] = bytes(N//p-p+1)
    primes = [i for i in range(11, N+1) if sieve[i]]
    w = Fraction(317)
    for p in primes[:9]:
        w *= factor(p, 7, 4)
    assert w < 32750
    # Accumulate the product and each charge forwards at higher precision.
    P = 10**36
    z = ceiling(w*P)
    amount = 0
    for p in primes:
        if p <= 3600:
            continue
        y = (p-1)**3
        amount += -(-(343*z)//(243*y))
        z += -(-(7*z*(7*p*p-2*p+1))//(4*y))
    amount += -(-(5*z)//(N-30030)**2)
    price = -(-(amount*S)//P)
    print('forward', price, flush=True)
    assert price <= 552265842105
    assert 95600000000000 + 552265842105 < 481*S//5000
    assert 1+sum(p-1 for p in primes[:10]) == 255
    assert '95600000000000 + 552265842105' in Path(__file__).with_name('Ten.lean').read_text()


if __name__ == '__main__':
    suffix()
    wheel()
    print('PASS')
