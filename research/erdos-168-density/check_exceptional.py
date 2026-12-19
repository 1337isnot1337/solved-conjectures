"""Finite checks for the exceptional-convergent argument in Erdős 168(ii).

A large prime denominator in the auxiliary slope keeps all tested floors
away from rational ties. No floating-point logarithms are used.
"""

from collections import Counter
from fractions import Fraction
from math import gcd

from check import labels


def examples():
    # Both choices of sign and both nonzero classes of q.
    selected = {}
    for q in range(13, 400):
        for p in range(19 * q // 12 + 1, (8 * q - 1) // 5 + 1):
            if (p + q) % 3 or gcd(p, q) != 1:
                continue
            sign = 1 if 2**p < 3**q else -1
            selected.setdefault((sign, q % 3), (p, q, sign))
            if len(selected) == 4:
                return list(selected.values())
    raise AssertionError("missing slope")


def centered(counts):
    return tuple(3 * c - sum(counts) for c in counts)


def subtract(b, a):
    return tuple(u - v for u, v in zip(b, a))


def check_example(p, q, sign, total):
    assert 19 * q < 12 * p and 5 * p < 8 * q
    n = 13
    length = Fraction(n) + Fraction(10007, 20011)
    theta = Fraction(p, q) + sign / (q * q * length)
    top, bottom = theta.numerator, theta.denominator
    assert bottom > 8 * q * n and Fraction(19, 12) < theta < Fraction(8, 5)

    def floor(k):
        return top * k // bottom

    def phase(k):
        return (-floor(k) - k) % 3

    def counts(i, j):
        # Literal preceding rows, dropping full triples within each row.
        # They add equal amounts to the three counts, even in rows 0, 1, 3.
        w = [1, 0, 0]
        for k in range(-j, i * bottom // top + 1):
            size = i - floor(k)
            assert size >= 0
            for a in range(size % 3):
                for color in labels(a, j + k):
                    w[color] += 1
        c = (i - j) % 3
        after = w.copy()
        for color in labels(i, j):
            after[color] += 1
        return centered([w[c], w[(c + 1) % 3], w[(c + 2) % 3]]), min(after) - min(w)

    table = [(-1, 0, 1), (0, 1, -1), (1, -1, 0)]
    if q % 3 == 2:
        table = [(x, z, y) for x, y, z in table]
    for level in range(4):
        d = level if sign == 1 else -level - 1
        first = int(level * q * length) + 1
        last = int((level + 1) * q * length)
        histogram = [0, 0, 0]
        for k in range(first, last + 1):
            t = ((p + q) // 3 * k) % q
            assert phase(k) == (-((3 * t + d) // q)) % 3
            if k < first + q:
                histogram[phase(k)] += 1
            total["strip entries"] += 1
        target = [0, 0, 0]
        if q % 3 == 1:
            target[-d % 3] = 1
        else:
            target[(1 + d) % 3] = -1
        assert centered(histogram) == centered(target)

        # Translate by three full periods well inside one strip.
        i = p * (n * level + 4) + 2
        j = q * (n * level + 4) + 3
        base = counts(i, j)[0]
        moved = [counts(i + 3 * p, j)[0], counts(i, j + 3 * q)[0]]
        if sign < 0:
            moved.reverse()
        for which, expected in enumerate((table[level % 3], table[(2 - level) % 3])):
            assert subtract(moved[which], base) == tuple(3 * a for a in expected)
            total["drift vectors"] += 1

    samples = set(range(7, 74))
    samples.update(range(3 * p * n - 22, 3 * p * n + 23))
    for i in sorted(samples):
        a, ea = counts(i, 1)
        b, eb = counts(i - 2, 2)
        h = i * bottom // top
        loss = h - (i - 2) * bottom // top
        delta = [(0, 0, 0), (-1, 0, 0), (0, 0, 1)][phase(h)]
        assert subtract(b, a) == centered(delta)
        assert not (ea and eb)
        total["row comparisons"] += 1
        total["positive first-row jumps"] += ea
        total[f"H difference {loss}"] += 1

    # A concrete ordinary deficit at the third return.
    if sign == 1:
        args = (3 * p * n, 6 * q)
    else:
        args = (6 * p, 3 * q * n)
    assert counts(*args)[1] == 0
    total["third-return deficits"] += 1


if __name__ == "__main__":
    totals = Counter()
    for params in examples():
        print("p, q, sign =", params)
        check_example(*params, totals)
    assert totals["positive first-row jumps"] > 0
    assert totals["H difference 1"] and totals["H difference 2"]
    print(dict(totals))
