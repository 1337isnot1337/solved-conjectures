"""Finite checks for the exponents, boundary conditions and projection estimates."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import ceil, isqrt


def require(condition):
    if not condition:
        raise ArithmeticError("check failed")


def check_exponents():
    prefixes = 0
    cuts = 0
    for b, length, d, s in product(
        range(2, 7), (1, 3, 7), range(1, 5),
        (1, Fraction(5, 4), 2, Fraction(9, 2), 9, 32),
    ):
        periods = [length * b**i for i in range(d)]
        gaps = {w: ceil(Fraction(w, s)) for w in periods}
        h = ceil(b * s)
        retained = {0}
        # Generate from the top down using the allowed lengths in each group.
        for w in reversed(periods):
            retained = {a + t * w for a in retained for t in range(b)}
        retained = {
            a + offset for a in retained for offset in range(length)
            if all((a + offset) % w <= w - gaps[w] for w in periods)
        }
        # Independently build from the bottom up and test every actual separation.
        current = set(range(length))
        for w in periods:
            new = set()
            for start in range(0, b * w, w):
                if start:
                    gap = start - max(new)
                    require(gap >= gaps[w] and h * gap >= start)
                    cuts += 1
                new.update(start + x for x in current if x <= w - gaps[w])
            current = new
        require(current == retained)
        lost = 0
        levels = d - int(length == 1)
        for x in range(length * b**d):
            lost += x not in retained
            require(lost * s <= (x + 1) * levels)
            prefixes += 1
    return prefixes, cuts


def check_epochs():
    for j in range(9, 4097):
        n = 2**j
        b = 2**isqrt(j)
        previous_b = 2**isqrt(j - 1)
        d = ceil(Fraction(j, isqrt(j))) - 2
        require(b**(d + 1) < n <= b**(d + 2))
        require(n % b == 0 and (n // 2) % previous_b == 0)
        gap = (n // 2) // previous_b
        require(n <= gap * b**2 and 2 * b * gap >= n)
    return 4096 - 8


def check_concentration():
    # Growth factor four permits the row sum bound three, all in integers.
    examples = 0
    for n in (8, 12):
        moduli = [(a, b) for a, b in combinations(range(1, n + 1), 2)
                  if b >= 4 * a]
        for mask in range(1, 1 << n):
            p = [j + 1 for j in range(n) if mask >> j & 1]
            g = max(Counter(x + y for x, y in product(p, repeat=2)).values())
            m = len(p)
            collisions = {}
            for q in range(1, n + 1):
                classes = Counter(x % q for x in p)
                count = sum(t * (t - 1) for t in classes.values())
                require((count + m) * len(classes) >= m**2)
                collisions[q] = q * count**2
            for a, b in moduli:
                require(collisions[a] + collisions[b] <= 6 * g * n * m**2)
                examples += 1
    return examples


def check_fibers():
    examples = 0
    for q in (2, 3, 4):
        def extract(p):
            classes = Counter((x - 1) % q for x in p)
            v = max(classes, key=classes.get)
            b = {(x - 1) // q + 1 for x in p if (x - 1) % q == v}
            require(len(classes) * len(b) >= len(p))
            return v, b

        small = []
        for mask in range(1, 1 << 7):
            p = [x for x in range(1, 8) if mask >> (x - 1) & 1]
            small.append((p, *extract(p)))
        for (p, v, b), (t, w, c) in product(small, repeat=2):
            original = Counter(x + y for x, y in product(p, t))
            for k, r in Counter(x + y for x, y in product(b, c)).items():
                require(r <= original[q * (k - 2) + 2 + v + w])
            examples += 1
    return examples


if __name__ == "__main__":
    print("initial segments and group cuts", *check_exponents())
    print("epoch transitions", check_epochs())
    print("set and modulus tests", check_concentration())
    print("mixed fiber tests", check_fibers())
