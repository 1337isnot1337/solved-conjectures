"""Exact coefficient certificate and small independent checks for groups.md.

Run with Python 3.10+ and no extra packages. All arithmetic is integral.
"""

from collections import Counter
from itertools import combinations, product
from math import factorial
from random import Random

DIM = 6


class Poly(dict):
    """Integer polynomials keyed by exponent of (x, y, z, L, a, b)."""

    def __add__(self, other):
        result = Poly(self)
        for key, value in poly(other).items():
            result[key] = result.get(key, 0) + value
        return result

    __radd__ = __add__

    def __neg__(self):
        return self * (-1)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        result = Poly()
        for u, c in self.items():
            for v, d in poly(other).items():
                if c and d:
                    key = tuple(i + j for i, j in zip(u, v))
                    result[key] = result.get(key, 0) + c * d
        return result

    __rmul__ = __mul__


def poly(value):
    if isinstance(value, int):
        return Poly({(0,) * DIM: value})
    return value


def terms(j, u, m, weight):
    """The basic, triple, two-pair and marker terms before catalogue scaling."""
    pair = j * (j - 1)
    triple = pair * (j - 2)
    base = 24 * m * m * u * (u - 1) + 12 * m * (m - 1) * pair * u
    three = 4 * (m - 1) * (m - 2) * triple
    four = 3 * (m - 1) * (m - 1) * triple * (j - 3)
    marker = 24 * m * weight * j * u
    return base, three, four, marker


def certificate():
    x, y, z, weight, a, b = (
        Poly({tuple(int(i == j) for i in range(DIM)): 1}) for j in range(DIM)
    )
    m = z + 2
    for deleted, j in product((False, True), (2, x + 3)):
        u = y + 1
        t = j + u - 2
        p = m * t
        n = p + int(not deleted)

        def q(h):
            k = j + h
            base, three, four, marker = terms(k, u - h, m, weight)
            if deleted:
                return (p - k) * (base + three + four) + (p - k + 1) * marker
            return ((1 + a) * (1 + b) * (base + marker)
                    + a * (1 + b) * three + b * (1 + a) * four)

        margin = (n - j) * (u + 1) * q(0) * q(0) - (n - j + 1) * u * q(-1) * q(1)
        bad = [(power, c) for power, c in margin.items() if c < 0]
        if bad:
            raise AssertionError(bad)
        print("deleted" if deleted else "general", "j=2" if j == 2 else "j>=3",
              sum(c > 0 for c in margin.values()), "positive coefficients, no negative")


def check_family(t, m, deleted, level, rng):
    """Enumerate ground sets directly. Use bit p for the marker."""
    p = t * m
    n = p + 1 - int(deleted)
    groups = [((1 << m) - 1) << (i * m) for i in range(t)]
    points = [range(i * m, (i + 1) * m) for i in range(t)]
    triples = {sum(1 << i for i in tri) for g in points for tri in combinations(g, 3)}
    doubles = {sum(1 << i for i in left + right)
               for g, h in combinations(points, 2)
               for left in combinations(g, 2) for right in combinations(h, 2)}

    def restrict(patterns):
        if level == 0:
            return set()
        if level == 1:
            return {mask for mask in sorted(patterns) if rng.randrange(2)}
        return patterns

    keep3, keep4 = restrict(triples), restrict(doubles)
    union = keep3 | keep4
    marker = 1 << p
    universe = (1 << (p + 1)) - 1 - (int(deleted) << (p - 1))
    feasible = set()
    counts = Counter()
    for mask in range(1 << (p + 1)):
        if mask & ~universe:
            continue
        regular = mask & (marker - 1)
        parts = [regular & g for g in groups if regular & g]
        excess = regular.bit_count() - len(parts)
        repeated = sum(part for part in parts if part.bit_count() > 1)
        if (excess == 0 or
                (mask & marker == 0 and (excess == 1 or repeated in union))):
            feasible.add(mask)
            counts[mask.bit_count(), bool(mask & marker)] += 1

    # An augmentation fails exactly when a big enough feasible set is
    # contained in the complement of the set of single-element extensions.
    if n <= 10:
        for mask in feasible:
            extensions = 0
            for i in range(p + 1):
                bit = 1 << i
                if bit & mask and (mask ^ bit) not in feasible:
                    raise AssertionError("downset")
                if not bit & mask and (mask | bit) in feasible:
                    extensions |= bit
            if any(other.bit_count() >= mask.bit_count() + 2 and not other & extensions
                   for other in feasible):
                raise AssertionError("augmentation")

    den3, den4 = max(1, len(triples)), max(1, len(doubles))
    for j in range(t + 3):
        u = t - j + 2
        base, three, four, marker_term = terms(j, u, m, 1)
        den = 24 * m * m * factorial(j) * factorial(u) * den3 * den4
        nom = m ** j * factorial(t)
        unmarked = (base * den3 * den4 + three * len(keep3) * den4
                    + four * len(keep4) * den3)
        marked = marker_term * den3 * den4
        if deleted:
            den *= p
            unmarked *= p - j
            marked *= p - j + 1
        for flag, value in enumerate((unmarked, marked)):
            if counts[j, bool(flag)] * den != nom * value:
                raise AssertionError((j, flag, value))
    if t == 7 and m == 2 and deleted:
        splits = Counter(mask.bit_count() for mask in feasible if (universe ^ mask) in feasible)
        if (splits[6], splits[7]) != (496, 512):
            raise AssertionError(splits)
    if (t, m, deleted, level) == (4, 4, False, 2):
        if 9 * counts[4, True] * counts[6, False] != 10 * counts[5, True] * counts[5, False]:
            raise AssertionError("cross ratio")


def small_checks():
    rng = Random(206)
    cases = 0
    for t, m in [(2, 2), (2, 4), (3, 3), (4, 2), (4, 3), (4, 4), (7, 2)]:
        for deleted, level in [(False, 0), (False, 1), (False, 2), (True, 2)]:
            check_family(t, m, deleted, level, rng)
            cases += 1
    print(cases, "enumerated systems match counts, both examples checked")


if __name__ == "__main__":
    certificate()
    small_checks()
