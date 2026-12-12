"""Exact histogram sieve for the two twisted 7-gluings, through norm < 6."""

from collections import Counter
from math import comb, isqrt


def histograms(size, mass, highest):
    """All nonzero-entry multiplicities with these two moments."""
    if size < abs(mass) or (size - mass) % 2:
        return
    if highest == 1:
        yield [1] * ((size + mass) // 2), [1] * ((size - mass) // 2)
        return
    for p in range(size // highest**2 + 1):
        for q in range(size // highest**2 - p + 1):
            rem = size - (p + q) * highest**2
            for a, b in histograms(rem, mass - (p - q) * highest, highest - 1):
                yield [highest] * p + a, [highest] * q + b


def cross_bound(pos, neg, b):
    """Upper bound on -n'An. Ignore all costs inside the negative sites."""
    # The same negative pair has at most two common positive neighbors.
    budget = 2 * comb(len(neg), 2)
    options = []
    for mask in range(1 << len(neg)):
        weight = sum(v for j, v in enumerate(neg) if mask >> j & 1)
        options.append((comb(mask.bit_count(), 2), weight))
    scores = {0: 0}
    for a in pos:
        new = {}
        for used, score in scores.items():
            for pairs, weight in options:
                if used + pairs <= budget:
                    cost = (a + b + weight) % 2
                    value = score + a * (2 * weight - cost)
                    t = used + pairs
                    new[t] = max(new.get(t, value), value)
        scores = new
    return max(scores.values())


def rows(second):
    """h=11N, i=n'n, j=m'm, Q=11z'z, R=11t't."""
    for b in range(17):
        c = ((-6 if second else 8) * b + 16) % 33 - 16
        a0, rem = divmod((12 if second else 17) * b + 2 * c, 33)
        assert not rem
        for h in range(2, 66, 2):
            if (h - (8 if second else -2) * b * b) % 11:
                continue
            total, rem = divmod(5 * h + b * b + c * c, 11)
            assert not rem
            for i in range(3 * b, total - 3 * abs(c) + 1, 2):
                j = total - i
                if not i or (j - c) % 2 or (not b and j < (11 if second else 8)):
                    continue
                q, r = 11 * i - b * b, 11 * j - c * c
                if 4 * r < q or 9 * q < r:
                    continue
                u = 2 * r - 3 * q if second else 3 * q - 2 * r
                dot, rem = divmod(u + 5 * b * c, 55)
                if rem or dot * dot > i * j:
                    continue
                g = (2 if second else -3) * i - 2 * dot + 3 * b * a0
                for pos, neg in histograms(i, 3 * b, isqrt(i)):
                    if len(pos) + len(neg) > 99:
                        continue
                    w = sum(a % 2 for a in pos + neg)
                    if 0 < w < 8:
                        continue
                    if g > sum(sum(t)**2 - sum(a*a for a in t) for t in (pos, neg)):
                        continue
                    if not second and g < 0 and cross_bound(pos, neg, b) < -g:
                        continue
                    yield b, c, h, i, j, dot, g, pos, neg


def check():
    for second in (False, True):
        actual = []
        for b, c, h, i, j, dot, g, pos, neg in rows(second):
            print("Y" if second else "X", b, c, h, i, j, dot, g,
                  dict(Counter(pos)), dict(Counter(neg)))
            assert all(a == 1 for a in pos)
            assert all(a == 1 for a in neg) or (not second and i == 18 and neg == [2])
            actual.append((b, c, h, i, j, dot, g))
        if second:
            assert actual == [
                (0, 0, 44, 8, 12, 0, 16),
                (1, -6, 52, 9, 18, 0, 18),
                (5, 3, 46, 15, 9, -3, 66),
            ]
        else:
            assert actual == [
                (0, 0, 44, 8, 12, 0, -24),
                (1, 8, 64, 9, 26, -2, -20),
                (1, 8, 64, 11, 24, 0, -30),
                (4, -1, 56, 14, 13, 2, -22),
                (4, -1, 56, 18, 9, 6, -42),
            ]
    quotient = [[2, 0, 0, 12, 0], [0, 2, 6, 6, 0], [0, 2, 0, 6, 6],
                [1, 1, 3, 3, 6], [0, 0, 3, 6, 5]]
    sizes = [3, 6, 18, 36, 36]
    for i, row in enumerate(quotient):
        assert sum(row) == 14
        for j, val in enumerate(row):
            assert sizes[i] * val == sizes[j] * quotient[j][i]
            square = sum(t * quotient[k][j] for k, t in enumerate(row))
            assert square + val == 12 * (i == j) + 2 * sizes[j]
    print("Eight histogram rows and the five-cell quotient pass.")


if __name__ == "__main__":
    check()
