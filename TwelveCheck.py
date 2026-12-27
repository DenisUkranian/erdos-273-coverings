"""Verify the two prime ranges, the partition, and the numerical comparisons."""
from bisect import bisect_right
from fractions import Fraction
from math import isqrt
from pathlib import Path
import sys
from TenCheck import N, S, ceiling, factor, wheel

if not __debug__:
    raise RuntimeError('Enable assertions')
caps = (166, 171, 174, 175, 196, 197, 196, 200, 208, 220, 229)
cases = [(10, 2500, 2503, 52791, 94140000000000, 2039238139554),
         (11, 14000, 14009, 71881, 96140000000000, 58958947475)]


def bounds():
    sieve = bytearray([1])*(N+1)
    for p in range(2, isqrt(N)+1):
        if sieve[p]:
            sieve[p*p::p] = bytes(N//p-p+1)
    primes = [q for q in range(11, N+1) if sieve[q]]
    # Compute the cost of one unit of moment, working backwards.
    P = 10**27
    v = -(-(5*P)//(N-30030)**2)
    charge = {}
    for q in reversed(primes):
        if q <= cases[0][1]:
            break
        y = (q-1)**3
        v += -(-(343*P)//(243*y)) - (-(7*v*(7*q*q-2*q+1))//(4*y))
        if q in (2503, 14009):
            charge[q] = v
    for k, bound, first, moment, early, late in cases:
        assert primes[bisect_right(primes, bound)] == first
        w = Fraction(317)
        for q, c in zip(primes[:k], caps[:k], strict=True):
            w *= factor(q, c, 100)
        assert ceiling(w) == moment
        assert -(-(charge[first]*moment*S)//P) == late
        # Compute an independent upper bound in the opposite direction.
        R = 10**36
        z = ceiling(w*R)
        total = 0
        for q in primes:
            if q <= bound:
                continue
            y = (q-1)**3
            total += -(-(343*z)//(243*y))
            z += -(-(7*z*(7*q*q-2*q+1))//(4*y))
        total += -(-(5*z)//(N-30030)**2)
        rounded = -(-(total*S)//R)
        assert rounded <= late
        assert early+late < 481*S//5000
        count = 1+sum(q-1 for q in primes[:k+1])
        assert count == (301 if k == 10 else 353)
        print('rank', k+1, 'cutoff', bound, 'moment', moment, 'backward', late,
              'forward', rounded, 'gap', 481*S//5000-early-late, flush=True)
    return primes


def verify(path, k, goal, primes):
    lines = Path(path).read_text().splitlines()
    tag, *data = lines.pop().split()
    nodes, leaves, largest, depth, expansions = map(int, data)
    assert tag == 'done' and len(lines) == leaves and nodes+32 == leaves*2
    cells = []
    for line in lines:
        tag, *data = line.split()
        cut, price, *active = map(int, data)
        assert tag == 'leaf' and 5 <= cut <= depth and 0 <= price <= goal
        assert len(active) <= k and active == [p for p in primes[:cut] if p in active]
        index = 0
        for p in primes[:cut]:
            index = 2*index + (p in active)
        width = 1 << (depth-cut)
        cells.append((index*width, width, price))
    assert max(a[2] for a in cells) == largest
    start = 0
    items = []
    for x, width, price in sorted(cells):
        assert x == start
        start += width
        items.append(f'⟨{x},{width},{price}⟩')
    assert start == 2**depth
    print('positions', k, 'leaves', leaves, 'depth', depth, 'maximum', largest)
    text = f'def table{k} : List Cell := [\n  ' + ',\n  '.join(items) + ']'
    assert text in Path(__file__).with_name('Twelve.lean').read_text()


if __name__ == '__main__':
    if len(sys.argv) != 3:
        raise SystemExit('Usage: python3 TwelveCheck.py ten.log eleven.log')
    primes = bounds()
    for file, (k, _, _, _, goal, _) in zip(sys.argv[1:], cases, strict=True):
        verify(file, k, goal, primes)
    wheel()
    print('PASS')
