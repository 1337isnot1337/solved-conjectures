"""Finite arithmetic checks for the fixed-rank construction. Standard library only."""

from fractions import Fraction
from itertools import combinations, product
from math import comb


def require(condition, label):
    if not condition:
        raise ValueError(label)


def multiply(p, q):
    result = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            result[i + j] += a * b
    return tuple(result)


def partitions(n, minimum=1):
    if n == 0:
        yield ()
    for part in range(minimum, n + 1):
        for rest in partitions(n - part, part):
            yield (part,) + rest


def box_checks():
    tested = 0
    for total in range(17):
        for parts in partitions(total):
            p = (1,)
            for a in parts:
                p = multiply(p, (1,) * (a + 1))
            require(p == p[::-1], ("symmetry", parts))
            start = max((total + 1) // 2, max(parts, default=0))
            for i in range((total + 1) // 2, total + 1):
                next_value = (p + (0,))[i + 1]
                require(p[i] >= next_value, ("unimodality", parts, i))
                require(i < start or p[i] > next_value, ("decrease", parts, i))
            tested += 1
    print("Box products through degree 16:", tested)


def prefix_checks():
    tested = 0
    for a in range(31):
        for c in range(a // 2 + 1):
            weights = [Fraction(1, comb(a, j)) for j in range(c + 1)] + [0]
            coeffs = [weights[j] - weights[j + 1] for j in range(c + 1)]
            require(min(coeffs) > 0, ("prefix weights", a, c))
            require(all(comb(a, i) * sum(coeffs[i:]) == 1 for i in range(c + 1)),
                    ("prefix expansion", a, c))
            tested += 1
    print("Binomial prefix expansions:", tested)
    families = 0
    for a in range(1, 7):
        for h in range(1, min(a, 4) + 1):
            counts = [set() for _ in range(a + 1)]
            for p in product(range(3), repeat=h):
                top = tuple((i, sum(c * i**j for j, c in enumerate(p)))
                            for i in range(1, a + 1))
                for size in range(a + 1):
                    counts[size].update(combinations(top, size))
            for size in range(h, a + 1):
                require(len(counts[size]) == 3**h * comb(a, size),
                        ("shared high face", a, h, size))
            families += 1
    print("Squarefree families from polynomial graphs:", families)


def binary_rank(columns):
    pivots = {}
    for value in columns:
        while value:
            bit = value.bit_length()
            if bit not in pivots:
                pivots[bit] = value
                break
            value ^= pivots[bit]
    return len(pivots)


def binary_h(weighted_columns):
    """Ignore a repeated choice inside a parallel class by independence."""
    rank = binary_rank(x for x, _ in weighted_columns)
    h = [0] * (rank + 1)
    for j in range(rank + 1):
        for chosen in combinations(weighted_columns, j):
            if binary_rank(x for x, _ in chosen) != j:
                continue
            ways = 1
            for _, count in chosen:
                ways *= count
            for k in range(rank - j + 1):
                h[j + k] += ways * (-1)**k * comb(rank - j, k)
    return tuple(h)


def monomials(variables, degree):
    if not variables:
        yield ()
        return
    for i in range(degree + 1):
        for rest in monomials(variables - 1, degree - i):
            yield (i,) + rest


def degree_list(family, top):
    h = [0] * (top + 1)
    for x in family:
        h[sum(x)] += 1
    return tuple(h)


def check_pure(family, top):
    for x in family:
        for i, power in enumerate(x):
            if power:
                lower = x[:i] + (power - 1,) + x[i + 1:]
                require(lower in family, ("divisor", x, i))
        if sum(x) < top:
            require(any(x[:i] + (p + 1,) + x[i + 1:] in family
                        for i, p in enumerate(x)), ("maximal", x))


def test_fixed_contraction():
    # Rank four. A rank-one flat of 800 parallel elements contracts to the Fano plane.
    # All eight binary columns have final bit 1 before contracting.
    copies = 800
    n_h = binary_h([(x, 1) for x in range(1, 8)])
    m_h = binary_h([(8, copies)] + [(x, 1) for x in range(9, 16)])
    require(n_h == (1, 4, 10, 13), ("contraction", n_h))
    low = set(monomials(5, 4))
    check_pure(low, 4)
    low_h = degree_list(low, 4)
    target = tuple(a - b for a, b in zip(m_h[1:], low_h[1:]))
    full = set(monomials(5, 3))
    families = [
        {x for x in full if not any(x[2:]) and x[1] <= k} for k in range(4)
    ]
    families += [
        {x for x in full if sum(bool(i) for i in x) <= 1},
        {x for x in full if sum(x[1:]) <= 2},
        full,
    ]
    profiles = []
    for family in families:
        check_pure(family, 3)
        profiles.append(degree_list(family, 3))
    # Four unimodular columns followed by three other profiles.
    weights = [52, 24, 20, 20, 48, 177, 59]
    require(all(sum(c * p[i] for c, p in zip(weights, profiles)) == 400 * n_h[i]
                for i in range(4)), "wrong interior expression")
    counts = [copies * c // 400 for c in weights]
    residual = [target[i] - sum(c * p[i] for c, p in zip(counts, profiles))
                for i in range(4)]
    # Solve in the four columns with entries 1 + min(k, i).
    tail = [residual[0]] + [residual[i] - residual[i - 1] for i in range(1, 4)] + [0]
    for k in range(4):
        counts[k] += tail[k] - tail[k + 1]
    require(min(counts) >= 0 and sum(counts) == copies - 2, ("rounding", counts))
    # Store at most one new variable per product. A zero tag means the lower layer.
    tagged = {(0, x) for x in low}
    next_tag = 1
    for count, family in zip(counts, families):
        for tag in range(next_tag, next_tag + count):
            tagged.update((tag, x) for x in family)
        next_tag += count
    h = [0] * 5
    for tag, x in tagged:
        h[sum(x) + bool(tag)] += 1
        require((0, x) in tagged, ("division of the new variable", tag, x))
    # Division and extensions in the common five variables were checked on each family.
    require(tuple(h) == m_h, ("full polynomial", h, m_h))
    print("Rank-four example with fixed Fano contraction:", h)
    print("Assigned profiles:", counts, "Monomials:", len(tagged))


if __name__ == "__main__":
    box_checks()
    prefix_checks()
    test_fixed_contraction()
