"""Exact finite cross-checks for the two rectangular density bounds."""

from fractions import Fraction
from math import lcm


def check(width, height):
    size = width * height
    scale = lcm(*range(1, size + 1))
    points = range(size)
    full = (1 << size) - 1
    rooted = range(1, full + 1, 2)
    boxes = []
    for i in points:
        a, b = i % width, i // width
        boxes.append(sum(1 << j for j in points
                         if j % width <= a and j // width <= b))
    lower = [t for t in rooted
             if all(not (t >> j & 1) or t & boxes[j] == boxes[j] for j in points)]

    def minimum(a, family):
        return min((a & t).bit_count() * scale // t.bit_count() for t in family)

    def add(a, b):
        total = 0
        for j in points:
            if a >> j & 1:
                total |= (b << j) & (boxes[size - 1 - j] << j)
        return total

    rect = {a: minimum(a, boxes) for a in rooted}
    tab = {a: minimum(a, lower) for a in rooted}
    for a in rooted:
        s = Fraction(tab[a], scale)
        h = Fraction(scale - rect[a], scale)
        p, d = s.numerator, s.denominator
        # Raise to d-p to avoid irrational exponents. The endpoint s=1 is trivial.
        if p < d:
            assert h ** (d - p) >= (1 - s) ** (d - p) * s ** p

    shadows = [add(x, full).bit_count() for x in range(full + 1)]
    for t in rooted:
        for x, count in enumerate(shadows):
            assert scale * add(x, t).bit_count() >= rect[t] * count

    tests = gaps = 0
    for b in rooted:
        powers = [1, b]
        for _ in range(2):
            powers.append(add(powers[-1], b))
        for a in rooted:
            alpha, s = rect[a], tab[a]
            for r, k in ((1, 2), (1, 3), (2, 3)):
                beta = rect[powers[k]]
                if alpha >= beta:
                    continue
                value = rect[add(a, powers[r])]
                # Clear the denominator in the chord bound, then raise to k.
                lhs = (value - alpha) * (beta - s) + s * (beta - alpha)
                assert value > alpha
                assert lhs ** k >= (beta - alpha) ** k * s ** (k - r) * beta ** r
                tests += 1
                gaps += s < alpha
    print(f"{width} by {height}: {len(rect)} input patterns, {len(shadows)*len(rect)} "
          f"coverage tests, {tests} growth tests ({gaps} with a density gap)")


if __name__ == "__main__":
    check(3, 2)
    check(3, 3)
