"""Finite supplement for the order ratio on cyclic groups. Standard library only."""

from fractions import Fraction
from itertools import combinations
from math import isqrt


def orders(n, points):
    """Try each length through n - 1. Weak representations include zero terms."""
    exact = {0}
    reachable = {0}
    weak = None
    for length in range(1, n):
        exact = {(x + y) % n for x in exact for y in points}
        reachable.update(exact)
        if weak is None and len(reachable) == n:
            weak = length
        if len(exact) == n:
            return Fraction(length, weak)
    return Fraction(0)


def covers(n, a, length):
    """Bit i marks reachability in at most the current number of steps."""
    bits = 1
    mask = (1 << n) - 1
    for _ in range(length):
        shifted = (bits | (bits << 1)) << a
        bits |= (shifted & mask) | (shifted >> n)
    return bits == mask


def cap(n, h):
    return min(n // 2, (h + 1) ** 2 // 2)


def main():
    for n in range(2, 10):
        ratio = max(orders(n, a) for c in range(2, n + 1)
                    for a in combinations(range(n), c))
        diameter = min(next(k for k in range(1, n) if covers(n, a, k))
                       for a in range(n))
        expected = 1 if n == 2 else max(2, Fraction(n - 1, diameter))
        if ratio != expected:
            raise ValueError((n, ratio, diameter))
        print(f"n={n} ratio={ratio} pair diameter={diameter}")

    strict = triples = 0
    for n in range(10, 4096):
        # From floor(sqrt(n)) on, the cap is n // 2 and its ratio decreases.
        lengths = range(1, isqrt(n) + 1)
        k = min(((n - 1) * h - 1) // cap(n, h) for h in lengths)
        # Start near minus the target diameter, then try every other step.
        start = n - isqrt(3 * n)
        steps = ((start + (-1) ** i * ((i + 1) // 2)) % n for i in range(n))
        if any(covers(n, a, k) for a in steps):
            strict += 1
        else:
            if n not in (17, 25):
                raise ValueError(("unresolved", n))
            if not any(covers(n, a, k + 1) for a in range(n)):
                raise ValueError(("no pair", n))
            target = Fraction(n - 1, k + 1)
            for h in lengths:
                if Fraction(cap(n, h), h) >= target:
                    if h * target != n // 2 or h >= isqrt(n):
                        raise ValueError(("tie test", n, h))
            for a in combinations(range(n), 3):
                if orders(n, a) >= target:
                    raise ValueError(("competing triple", n, a))
                triples += 1
            print(f"n={n} pair diameter={k + 1} no competing triple")
    print(f"{strict=} {triples=}")
    if (strict, triples) != (4084, 2980):
        raise ValueError("Unexpected totals")


if __name__ == "__main__":
    main()
