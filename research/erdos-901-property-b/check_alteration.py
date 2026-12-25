"""Finite identities behind the alteration bound. No asymptotic constants are fitted."""

from fractions import Fraction as Q
from itertools import combinations
from math import comb, factorial


def layers(n, v):
    # Identify each class by the side omitting vertex 0.
    N = 2*v
    total = comb(N, n)
    sets = [sum(1 << j for j in points) for points in combinations(range(N), n)]
    hits = [0] * total
    w = [0] * (v + 1)
    for side in range(0, 1 << N, 2):
        j = abs(side.bit_count() - v)
        expected = comb(v + j, n) + comb(v - j, n)
        triangular = sum((j - abs(d)) * comb(v + d - 1, n - 2)
                         for d in range(1-j, j))
        assert expected == 2 * comb(v, n) + triangular
        miss = (total - expected)**3  # three initial samples, common denominator omitted
        w[j] += miss
        count = 0
        for i, edge in enumerate(sets):
            if side & edge in (0, edge):
                hits[i] += miss
                count += 1
        assert count == expected
    assert min(hits) == max(hits)
    assert total * hits[0] == sum((comb(v+j, n) + comb(v-j, n)) * w[j] for j in range(v+1))
    return 1 << (N - 1)


def matching(l):
    # Count partial bijections by choosing positions in each group.
    second = [list(combinations(range(l), j)) for j in range(l+1)]
    for j in range(l+1):
        choices = sum(factorial(j) for _ in second[j] for _ in second[j])
        assert choices == comb(l, j)**2 * factorial(j)
        assert choices <= comb(l, j) * l**j


def trimming():
    # All triples on six classes, with nonuniform rational weights.
    vertices = range(6)
    groups = list(combinations(vertices, 3))
    weights = {g: Q((i % 5) + 1, 24) for i, g in enumerate(groups)}
    cap = Q(1, 6)

    def degree(s):
        return sum(x for g, x in weights.items() if set(s).issubset(g))

    constraints = [((v,), Q(1)) for v in vertices]
    constraints += [(pair, cap) for pair in combinations(vertices, 2)]
    excess = sum(max(0, degree(s) - b) for s, b in constraints)
    initial = sum(weights.values())
    for s, bound in constraints:
        over = max(0, degree(s) - bound)
        for g in groups:
            if set(s).issubset(g):
                amount = min(weights[g], over)
                weights[g] -= amount
                over -= amount
        assert over == 0 and degree(s) <= bound
    assert 0 < initial - sum(weights.values()) <= excess
    for v in vertices:
        weights[v,] = 1 - degree((v,))
    assert all(w >= 0 for w in weights.values())
    for size in range(1, 7):
        for subset in combinations(vertices, size):
            union = sum(x for g, x in weights.items() if set(subset).intersection(g))
            assert size - comb(size, 2)*cap <= union <= size
    return 63


if __name__ == "__main__":
    count = sum(layers(n, v) for v in range(3, 6) for n in range(2, v+1))
    for length in range(1, 9):
        matching(length)
    unions = trimming()
    print(f"Passed {count} classes, matching coefficients through 8 and {unions} union bounds.")
