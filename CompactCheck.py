"""Recompute the cubic tail independently and match every published row."""
import re
import sys
from math import isqrt
from pathlib import Path

if not __debug__:
    raise RuntimeError("Enable assertions")
S = 10**15
N = 20_000_000
sieve = bytearray([1]) * (N + 1)
for k in range(2, isqrt(N) + 1):
    if sieve[k]:
        sieve[k*k::k] = bytes(N//k - k + 1)
primes = [p for p in range(2, N + 1) if sieve[p]]
assert len(primes) == 1270607


def cap(p, y):
    if p <= y:
        return 1, 1
    if p <= 5000:
        return 4, 3
    if p <= 100000:
        return 3, 2
    return 5, 4


def tail(y):
    # Single upward division of the complete local factor, with unbounded integers.
    value = S//2
    for p in primes:
        a, b = cap(p, y)
        value += -(-(value*a*(7*p*p-2*p+1)) // (b*(p-1)**3))
    return -(-(5*value) // (N-30030)**2)


def logcheck(p):
    unit = 2**60
    h = (p-1).bit_length()
    z = p*unit >> h
    for _ in range(5):
        h *= 2
        z = -(-z*z//unit)
        if z*2 <= unit:
            z *= 2
            h -= 1
    assert (1 << h) >= p**32


for prime in primes:
    if prime > 65521:
        break
    logcheck(prime)

assert next(sys.stdin).split() == ['smooth','5842','1401733877527739','10852348016280360']
cost = {}
numbers = {}
for line in sys.stdin:
    kind, *fields = line.split()
    if kind == 'primes':
        y, early, middle, end, total = map(int, fields)
        assert 103 <= y <= 65521 and y not in cost
        assert min(early, middle, end) >= 0 and early+middle+end == total
        direct = tail(y)
        assert direct <= end
        print('cutoff', y, 'direct cubic tail', direct, 'reported upper', end, flush=True)
        cost[y] = early+middle, end
    else:
        assert kind == 'size'
        y, bits, wide, missed = map(int, fields)
        assert 20 <= bits <= 96 and wide >= 0 and (y, bits) not in numbers
        assert sum(cost[y])+wide == missed
        numbers[y, bits] = wide, missed
assert len(cost) == 12 and len(numbers) == 77*len(cost)
src = Path(__file__).with_name('Compact.lean').read_text()
rows = [list(map(int, re.findall(r'\d+', line))) for line in src.splitlines()
        if line.startswith('  (⟨')]
assert len(rows) == 12
for bits, y, wide, before, end, missed, h in rows:
    assert cost[y] == (before, end)
    assert numbers[y, bits] == (wide, missed)
    assert (h-1)*481*S < 5000*1000*missed <= h*481*S
    print('row', bits, y, missed, h)
print('PASS')
