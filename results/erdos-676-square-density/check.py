"""Finite checks for the square-modulus density proof. Run with Python 3.10+."""

from functools import cache
from itertools import combinations, product
from math import gcd, isqrt, lcm

BASES = (2, 3, 4, 6, 8, 12, 24)
PERIOD = lcm(*BASES) ** 2
LIMIT = 3 * PERIOD + 11


def profiles():
    for widths in product(range(5), range(10), range(17)):
        yield tuple(zip(BASES[:3], widths))
    for r in range(1, 25):
        yield tuple((m, min(m * m, r)) for m in BASES)
        yield tuple((m, (r * (m + 3) + 7) % (m * m + 1)) for m in BASES)
    for delta in (-1, 0, 1):
        yield tuple((m, m + delta) for m in BASES)
        yield tuple((m, m * m if m % 3 == delta + 1 else m * m - 1) for m in BASES)


@cache
def largest_square_root(a):
    return max(s for s in range(1, isqrt(a) + 1) if a % (s * s) == 0)


@cache
def hits(m, w, a0, cap):
    bits = 0
    for n in range(1, LIMIT + 1):
        a, b = divmod(n, m * m)
        if a >= a0 and b < w and (cap is None or largest_square_root(a) <= cap):
            bits |= 1 << n
    return bits


@cache
def periodic(m, w):
    return sum(1 << n for n in range(PERIOD) if n % (m * m) < w)


def check(rows):
    # All densities here are scaled by PERIOD.
    rows = [(m, w) for m, w in rows if w]
    mass = sum(PERIOD // (m * m) * w for m, w in rows)
    levels = {}
    for (m, w), (l, h) in combinations(rows, 2):
        g = gcd(m, l) ** 2
        f = max(w, h)
        weight = (PERIOD // (m * m) * w) * (PERIOD // (l * l) * h)
        levels[g, f] = levels.get((g, f), 0) + 2 * weight
        common = (periodic(m, w) & periodic(l, h)).bit_count()
        compatible = sum(b % g == c % g for b in range(w) for c in range(h))
        assert common == compatible * (PERIOD // lcm(m, l) ** 2)
        if g <= f:
            assert common * PERIOD * f <= weight * (f + g)
        else:
            assert compatible == min(w, h)
    for g, f in levels:
        if g <= f:
            total = sum(v for (a, b), v in levels.items() if a * f >= b * g)
            assert total * g <= 4 * mass * PERIOD * f

    # Count later residue hits inside the progression used for positivity.
    modulus = 1
    avoiding = (1 << PERIOD) - 1
    for m, w in rows:
        progression = sum(1 << n for n in range(modulus - 1, PERIOD, modulus))
        conditional = (progression & periodic(m, w)).bit_count()
        assert conditional * m * m <= w * progression.bit_count()
        modulus = lcm(modulus, m * m)
        avoiding &= ~periodic(m, w)
    assert bool(avoiding) == all(w < m * m for m, w in rows)

    for a0, cap in product((1, 2), (1, 2, 5, 6)):
        for m, w in rows:
            c = hits(m, w, a0, None).bit_count()
            z = hits(m, w, a0, cap).bit_count()
            assert 0 <= w * LIMIT - c * m * m <= (a0 + 1) * w * m * m
            assert 0 <= (c - z) * cap * m * m <= w * LIMIT
        for (m, w), (l, h) in combinations(rows, 2):
            d = gcd(m, l)
            g, f = d * d, max(w, h)
            count = (hits(m, w, a0, cap) & hits(l, h, a0, cap)).bit_count()
            if g <= f:
                assert (count - w * h) * (m * l) ** 2 * f <= w * h * LIMIT * (f + g)
            else:
                v = l // d
                assert count * (m * v) ** 2 <= w * LIMIT
                assert v <= cap or count == 0


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions")
    assert largest_square_root(36) == 6
    count = 0
    for profile in profiles():
        check(profile)
        count += 1
    print(f"Passed {count} width profiles, period {PERIOD}, interval 1..{LIMIT}, 8 truncation cases per profile")
