"""Exact small tests for the path cuts and the rectangular density bound."""

from fractions import Fraction
from functools import lru_cache
from math import gcd


def require(test, data):
    if not test:
        raise AssertionError(data)


def check_area():
    widths = [15, 27, 41, 73, 109, 153, 218, 298, 388, 504, 628, 763, 879, 1000, 1000]
    costs = [3 * sum(widths[:j+2]) - 8 * sum(widths[max(0, j-3):j])
             for j in range(14)]
    require(max(costs) == 132, costs)
    c = Fraction(16, 25)
    for w, expected in [(Fraction(8, 7), Fraction(1, 112)),
                        (Fraction(8, 5), Fraction(3, 400))]:
        amount = Fraction(5, 16) * (c * (1 + 1/w) - 1) * (w - 1)
        require(amount == expected and amount > Fraction(max(costs), 25000), w)
    print("Area certificate", *costs)


def check_weights():
    count = 0
    for k in range(2, 33):
        for r in range(1, k):
            m = k - r
            for a, b in [(2, 3), (1, 1), (3, 2)]:
                c = Fraction(a, b)
                weights = [0] * r
                for i in range(1, r // gcd(k, r) + 1):
                    weights[i * m % r] = c ** ((i - 1) * m)
                # At fixed time l, distance j to the starts is eligible
                # precisely when j <= l < j + k - r.
                normalizer = sum(weights)
                expected = (c**k - c**r) / (c**r - 1) if a != b else Fraction(m, r)
                times = [weights[l % r] * c ** (k - l) for l in range(k)]
                for j in range(1, r + 1):
                    actual = sum(times[j:j + m]) / normalizer
                    require(actual == expected, (k, r, c, j, actual, expected))
                    count += 1
    return count


@lru_cache(maxsize=None)
def compare(a, s, b, d, t, k, r, height):
    # Inputs are exact rational densities, b > a > 0 and d < b.
    z = (b - t) / s
    if z == 1:
        require((d - a) * k >= (b - a) * r, (a, s, b, d, t, k, r))
    else:
        u = ((d - a) * z + b - d) / (b - a)
        require((u**k - z**r) * (z - 1) >= 0, (a, s, b, d, t, k, r))
    if height == 2:
        good = (b / a) ** (k - r) <= 2**k
    else:
        good = (b / a) ** (k - r) * 5**k <= 6**k
    if good or a >= Fraction(5, 8) or s / a + t / b >= 1:
        require(d**k >= a ** (k - r) * b**r, (a, s, b, d, t, k, r))
    return good


def boxes(width, height):
    volume = width * height
    masks = range(1, 1 << volume, 2)
    rectangles = [sum(1 << (width * y + x) for y in range(j) for x in range(i))
                  for i in range(1, width + 1) for j in range(1, height + 1)]
    tableaux = {0}
    for box in rectangles:
        tableaux |= {u | box for u in tableaux}
    tableaux.remove(0)

    def densities(sets):
        return {mask: min(Fraction((mask & q).bit_count(), q.bit_count()) for q in sets)
                for mask in masks}

    rect = densities(rectangles)
    tab = densities(tableaux)
    labels = {mask: [x for x in range(volume) if mask >> x & 1] for mask in masks}
    plus = [[0] * volume for _ in range(volume)]
    for i in range(volume):
        for j in range(volume):
            if i % width + j % width < width and i + j < volume:
                plus[i][j] = 1 << (i + j)
    sums = {}
    for u in masks:
        for v in masks:
            temp = 0
            for i in labels[u]:
                for j in labels[v]:
                    temp |= plus[i][j]
            sums[u, v] = temp

    total = comparisons = covered = below = equal = 0
    for base in masks:
        powers = [1]
        for k in range(1, 6):
            powers.append(sums[powers[-1], base])
            b = rect[powers[k]]
            for r in range(1, k):
                for start in masks:
                    total += 1
                    a, s = rect[start], tab[start]
                    mid = sums[start, powers[r]]
                    d, t = rect[mid], tab[mid]
                    require(d >= a and t >= s, (start, base, k, r))
                    if a < b and d < b:
                        comparisons += 1
                        below += b - t < s
                        equal += b - t == s
                        good = compare(a, s, b, d, t, k, r, height)
                        covered += good and s < a
    return total, comparisons, below, equal, covered


def main():
    require(17**17 * 625**25 > 42**17 * 336**25, "17/25 cutoff")
    check_area()
    print("Layer coefficients checked", check_weights())
    print("width height total comparisons z<1 z=1 short-side cases with s<a")
    for n, m in [(4, 2), (3, 3)]:
        print(n, m, *boxes(n, m))


if __name__ == "__main__":
    main()
