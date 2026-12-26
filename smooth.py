"""Exhaustive 5040 calculation, followed by a uniform tail bound. Python 3.10+."""
from collections import defaultdict
from fractions import Fraction
from functools import cache
from itertools import product
from math import gcd, isqrt, lcm

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

Q, P = 720, 5040
T = 10**12


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


admissible = [m for m in range(4, P + 1) if P % m == 0 and prime(m + 1)]
initial = [m for m in admissible if Q % m == 0 and m <= 60]
remaining = [m for m in admissible if Q % m == 0 and m > 60]
lift = [m // 7 for m in admissible if m % 7 == 0]
assert initial == [4, 6, 10, 12, 16, 18, 30, 36, 40, 60] and lcm(*initial) == Q
assert remaining == [72, 180, 240]
assert sorted(initial + remaining + [7 * d for d in lift]) == admissible


@cache
def classes(period, m):
    assert period % m == 0
    return tuple(sum(1 << i for i in range(r, period, m)) for r in range(m))


@cache
def sides(mods):
    """Canonical placements within one parity, on the variable (x-s)/2."""
    if not mods:
        return [((1 << 360) - 1, ())]
    m = mods[-1]
    out = []
    for free, placed in sides(mods[:-1]):
        assert free
        seen = set()
        for r, block in enumerate(classes(360, m // 2)):
            if not free & block:
                continue
            key = tuple(gcd(r - a, gcd(m, n) // 2) for a, n in zip(placed, mods))
            if key not in seen:
                seen.add(key)
                out.append((free & ~block, placed + (r,)))
    return out


def masks():
    pairs = set()
    forms = 0
    for tail in product((0, 1), repeat=9):
        side = dict(zip(initial, (0,) + tail, strict=True))
        if any(side[m] < side[2 * m] for m in (6, 18, 30)):
            continue
        a, b = [sides(tuple(m for m in initial if side[m] == s)) for s in (0, 1)]
        forms += len(a) * len(b)
        pairs.update((x, y) for x, _ in a for y, _ in b)
    assert (forms, len(pairs)) == (13836, 13700)
    for x, y in sorted(pairs):
        yield sum((((x if i % 2 == 0 else y) >> (i // 2)) & 1) << i for i in range(Q))


def maximum(x, d):
    return max((x & c).bit_count() for c in classes(Q, d))


def lower(x, rest):
    return (7 * (x.bit_count() - sum(maximum(x, d) for d in rest))
            - sum(maximum(x, d) for d in lift))


def certify(x, rest, bound):
    if bound >= 871:
        return
    assert rest, "A leaf falls below the proposed lower bound"
    m, *tail = rest
    peak = maximum(x, m)
    seen = set()
    for c in classes(Q, m):
        if bound + 7 * (peak - (x & c).bit_count()) >= 871:
            continue
        child = x & ~c
        if child not in seen:
            seen.add(child)
            certify(child, tail, lower(child, tail))


def costs():
    # Include 2n up to twice the cutoff, and bound everything beyond it.
    nums = [1]
    for q in (2, 3, 5, 7):
        # Newly appended powers of q are visited in this same loop.
        for n in nums:
            if n * q <= 10**10:
                nums.append(n * q)
    assert len(nums) == len(set(nums)) == 7575
    tail = (35 * T // 8 - sum(T // n for n in nums) + 1) // 2
    assert tail == 68392
    cost = defaultdict(int)
    for n in nums:
        m = 2 * n
        if P % m and prime(m + 1):
            g = gcd(m, Q)
            cost[g] += (T * g + m - 1) // m
    return cost, tail


def main():
    # One explicit placement attaining the finite minimum.
    witness = [0, 1, 0, 3, 2, 5, 14, 3, 17, 6, 35, 9, 22, 71, 58, 29, 177,
               21, 225, 134, 10, 141, 191, 323, 2205]
    pairs = list(zip(admissible, witness, strict=True))
    assert len(pairs) == 25 and all(0 <= a < m for m, a in pairs)
    assert sum(all(i % m != a for m, a in pairs) for i in range(P)) == 871

    cost, tail = costs()
    result = P * T
    for x in masks():
        bound = lower(x, remaining)
        certify(x, remaining, bound)
        loss = sum(c * maximum(x, d) for d, c in cost.items())
        result = min(result, max(871, bound) * T - 7 * loss - P * tail)
    density = Fraction(result, P * T)
    assert density == Fraction(196892336261633, 2520000000000000) > Fraction(5, 64)
    print("Minimum for the 25 divisors of 5040:", 871)
    print("Lower density for all admissible 7-smooth moduli:", density)


if __name__ == "__main__":
    main()
