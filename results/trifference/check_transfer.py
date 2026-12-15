"""Compare the defining polynomial with the signed sum on restricted codes.

Use exact rational values of E = exp(h), factoring E^(-n) outside each
square. The two sides have degree at most n in p. For each E we compare
them at n+1 points. These finite tests do not establish the general bound.
"""

from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import prod


def trifferent(code):
    return all(any(len(set(t)) == 3 for t in zip(*triple))
               for triple in combinations(code, 3))


def examples():
    for n in (1, 2):
        words = list(product(range(3), repeat=n))
        for m in range(1, len(words) + 1):
            for code in combinations(words, m):
                if trifferent(code):
                    yield code
    tetra = [(a, b, (a+b) % 3, (a-b) % 3) for a, b in product(range(3), repeat=2)]
    yield tetra
    yield [word + (0,) for word in tetra]


def distance(x, y):
    return sum(a != b for a, b in zip(x, y))


def coefficients(code, E):
    """Expand the squares of (36), removing the diagonal separately."""
    n = len(code[0])
    coeff = [Q(0)] * (n + 1)
    for x in code:
        rows = [(y, (E/2) ** distance(x, y)) for y in code if y != x]
        for mask in range(1 << n):
            coords = [i for i in range(n) if mask & (1 << i)]
            terms = [w * prod((0, 1, -1)[(y[i] - x[i]) % 3] for i in coords)
                     for y, w in rows]
            coeff[len(coords)] += sum(terms)**2 - sum(v*v for v in terms)
    return [v / (len(code) * E**n) for v in coeff]


def restrictions(code, E):
    """Group signed sums by the number of free positions, before averaging."""
    n = len(code[0])
    groups = [Q(0)] * (n + 1)
    counts = [0] * (n + 1)
    for choices in product((-1, 0, 1, 2), repeat=n):
        free = [i for i, b in enumerate(choices) if b == -1]
        kept = [x for x in code if all(a != b for a, b in zip(x, choices))]
        k = len(free)
        counts[k] += len(kept)
        if len(kept) < 3:
            continue
        image = {x: tuple(x[i] for i in free) for x in kept}
        assert len(set(image.values())) == len(kept)
        assert trifferent(tuple(image.values()))
        for x, y, z in permutations(kept, 3):
            rainbow = sum(len({x[i], y[i], z[i]}) == 3 for i in free)
            tilt = E ** (distance(x, y) + distance(x, z) - n)
            groups[k] += Q((-1)**rainbow, 2**distance(image[y], image[z])) * tilt
    return groups, counts


def check(code, E):
    assert trifferent(code)
    n = len(code[0])
    coeff = coefficients(code, E)
    groups, counts = restrictions(code, E)
    for j in range(n + 1):
        p = Q(j, n)
        # Restricting to one forbidden letter has weight (1-p)/3,
        # multiplied by the normalization 3/2 in the transfer identity.
        weights = [p**k * ((1-p)/2)**(n-k) / len(code) for k in range(n + 1)]
        assert sum(w*c for w, c in zip(weights, counts)) == 1
        lhs = sum(c * (1+2*p)**i for i, c in enumerate(coeff))
        rhs = sum(w*s for w, s in zip(weights, groups))
        assert lhs == rhs, (code, E, p, lhs, rhs)
    return n + 1


if __name__ == "__main__":
    codes = list(examples())
    total = sum(check(code, E) for code in codes for E in (Q(1), Q(3, 2)))
    print(f"{len(codes)} codes, {total} exact polynomial and survival comparisons.")
