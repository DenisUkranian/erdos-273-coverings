"""Directed integer arithmetic for the cutoff argument in FINITE.md."""
from math import isqrt

if not __debug__:
    raise RuntimeError("Enable assertions")

S = 10**32
K, A = 20, 52
Q = 2**A
D = 12
B = 768
assert B % D == 0


def up(x, y):
    assert x >= 0 and y > 0
    return (x + y - 1) // y


def root(n):
    # Floor of S times n^(11/12). Two square roots and a cube root.
    x = isqrt(isqrt(S**12 * n**11))
    a = 1 << ((x.bit_length() + 2) // 3)
    while True:
        b = (2*a + x // (a*a)) // 3
        if b >= a:
            break
        a = b
    assert a**12 <= S**12 * n**11 < (a+1)**12
    return a


def factor(n, a, b):
    # Upper bounds on the two product factors for p >= n, cap a/b.
    x = n-1
    return S + up(S*a*(3*x+2), b*x*x), S + up(S*S*a, b*(root(n)-S))


def power(x, n):
    y = S
    while n:
        if n % 2:
            y = up(y*x, S)
        x = up(x*x, S)
        n //= 2
    return y


def check(uniform):
    limit = 2**K
    live = bytearray([1]) * (limit + 1)
    w, h = S//2, S
    count = 0
    for p in range(2, limit + 1):
        if not live[p]:
            continue
        count += 1
        if p*p <= limit:
            live[p*p::p] = bytes((limit-p*p)//p + 1)
        a, b = (20 if p <= 7 else 36 if p <= 13 else 34 if p <= 19 else
                37 if p == 23 else 40, 20) if p <= 16384 else (4, 3)
        f, g = factor(p, 1, 1) if uniform else factor(p, a, b)
        w = up(w*f, S)
        h = up(h*g, S)
    assert count == 82025
    print('initial', count, up(w, S), up(h, S))
    for k in range(K, A):
        n = 2**k
        f, g = factor(n+1, 1, 1) if uniform else factor(n+1, 4, 3)
        r = (2*n)//k
        w = up(w*power(f, r), S)
        h = up(h*power(g, r), S)
    print('full', up(w, S), up(h, S))
    W, H = up(w, S), up(h, S)
    large_prime = up(10**15 * 27*W, 20*(Q-30030))
    large_size = up(10**15 * H, 2**(B//D))
    print('units of 10^(-15)', large_prime, large_size, large_prime+large_size)
    if uniform:
        assert (W, H) == (1552014, 400189488)
        assert large_prime + large_size == 486928
    else:
        assert (W, H) == (611384528, 624138580071)
        assert large_prime + large_size == 217103380
        margin = 96200000000000 - 85725735310020 - 13092*800000000 - large_prime - large_size
        print('margin', margin)
        assert margin == 447586600


if __name__ == '__main__':
    print('Uniform density')
    check(True)
    print('Capped redistribution')
    check(False)
