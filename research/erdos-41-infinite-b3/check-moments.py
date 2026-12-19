"""Check the integer moment identities directly on finite B_3 sets.

Run python3 check-moments.py. No numerical integration is used.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from math import prod


def triple_unique(points):
    sums = [sum(t) for t in combinations_with_replacement(points, 3)]
    return len(sums) == len(set(sums))


def energies(points):
    counts = Counter(a - b for a in points for b in points)
    return {k: Q(v, len(points)) for k, v in counts.items()}


def constant_term(u, v, w):
    return sum(
        a * b * w.get(-i - j, 0)
        for i, a in u.items()
        for j, b in v.items()
    )


def check(groups):
    m = list(map(len, groups))
    spectra = list(map(energies, groups))
    centered = [{k: v for k, v in y.items() if k} for y in spectra]
    one = {0: Q(1)}
    total = Counter()
    for i, u in enumerate(centered):
        total.update(u)
        assert spectra[i][0] == 1
        for j, v in enumerate(centered):
            var = 1 - Q(1, m[i]) if i == j else 0
            assert constant_term(u, v, one) == var
            for k, w in enumerate(centered):
                skew = 2 * (1 - Q(1, m[i])) * (1 - Q(2, m[i])) if i == j == k else 0
                assert constant_term(u, v, w) == skew
                if len({i, j, k}) == 3:
                    assert constant_term(spectra[i], spectra[j], spectra[k]) == 1
    assert constant_term(total, total, total) == 2 * sum(
        (1 - Q(1, t)) * (1 - Q(2, t)) for t in m
    )
    # The lower arc bound for three different groups cannot exceed one.
    h = max([1] + [max(g) - min(g) for g in groups])
    for i, j, k in combinations_with_replacement(range(len(m)), 3):
        if i < j < k:
            assert 9 * prod(m[t] for t in (i, j, k)) <= 64 * h


def main():
    count = 0
    for points in [(1, 2, 5, 17, 65), (1, 4, 16, 64, 256), (2, 7, 19, 52)]:
        assert triple_unique(points)
        for labels in product(range(3), repeat=len(points)):
            groups = [
                [x for x, s in zip(points, labels) if s == t]
                for t in sorted(set(labels))
            ]
            check(groups)
            count += 1
    # Even the Sidon property alone does not imply the third moment.
    bad = [1, 2, 4]
    assert not triple_unique(bad)
    y = energies(bad)
    assert constant_term(y, y, y) != 1 + 3 * Q(2, 3) + 2 * Q(2, 3) * Q(1, 3)
    print("Verified", count, "labeled groupings and a Sidon countercheck.")


if __name__ == "__main__":
    main()
