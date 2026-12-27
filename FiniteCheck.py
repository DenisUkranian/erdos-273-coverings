"""Independent product check by a linear sieve and binary search."""
from bisect import bisect_right

if not __debug__:
    raise RuntimeError("Enable assertions")

scale = 1 << 128
bound = 1 << 20
least = [0] * (bound + 1)
primes = []
for i in range(2, bound + 1):
    if not least[i]:
        least[i] = i
        primes.append(i)
    for j in primes:
        if i*j > bound:
            break
        least[i*j] = j
        if i % j == 0:
            break
assert len(primes) == 82025


def multiply(a, b):
    return -(-a*b // scale)


def power(a, n):
    r = scale
    for digit in bin(n)[2:]:
        r = multiply(r, r)
        if digit == '1':
            r = multiply(r, a)
    return r


W = [scale//2] * 2
H = [scale] * 2
for p in primes + [2**k+1 for k in range(20, 52)]:
    t = p**11 * scale**12
    lo, hi = 0, p * scale
    while hi-lo > 1:
        mid = (lo+hi)//2
        if mid**12 > t:
            hi = mid
        else:
            lo = mid
    assert lo**12 <= t < hi**12
    n = 1 if p <= bound else 2*(p-1)//(p.bit_length()-1)
    i = bisect_right([11, 17, 23, 29, 16385], p)
    # Caps have common denominator 60. Add one unit even at exact division.
    for ix, cap in enumerate((60, [60, 108, 102, 111, 120, 80][i])):
        a = scale + 1 + scale*cap*(3*p-1)//(60*(p-1)**2)
        b = scale + 1 + scale**2*cap//(60*(lo-scale))
        W[ix] = multiply(W[ix], power(a, n))
        H[ix] = multiply(H[ix], power(b, n))

out = [-(-x//scale) for x in W+H]
print(out)
assert out == [1552014, 611384528, 400189488, 624138580071]
print('PASS')
