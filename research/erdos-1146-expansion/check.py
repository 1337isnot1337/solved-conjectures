"""Finite checks for the digit-change proofs. Run with Python 3.12+."""

from fractions import Fraction
from itertools import combinations
from math import gcd, prod


def require(condition, context):
    if not condition:
        raise ValueError(context)


def distance(t):
    return abs(t - round(t))


def local_norm(n, base):
    """Product of p-adic absolute values over the primes dividing base."""
    require(n != 0, "zero difference")
    factor = 1
    while (d := gcd(n, base)) > 1:
        n //= d
        factor *= d
    return Fraction(1, factor)


def line(records, x, tag):
    """Test the height and the three products on a vertical section."""
    _, b, c = tag
    cuts = sorted((lo[1], 1 / (x * lo[2]), lo, xi)
                  for xi, lo, hi in records if lo[0] < x < hi[0])
    if len(cuts) < 2:
        return 0
    require(all(top <= lower for (_, top, _, _), (lower, _, _, _) in zip(cuts, cuts[1:])), tag)
    span = cuts[-1][1] / cuts[0][0]
    corners = [lo for _, _, lo, _ in cuts]
    scale = max(lo[0] for lo in corners) * max(lo[1] for lo in corners)
    scaled = [(xi - cuts[0][3]) * scale for _, _, _, xi in cuts]
    require(all(t.denominator == 1 for t in scaled), tag)
    common = gcd(*map(int, scaled))
    vector = [int(t) // common for t in scaled]
    require(max(map(abs, vector)) <= span, tag)

    bound = actual = 1
    for k, base in enumerate((b, c, None)):
        root = min(range(len(cuts)), key=lambda i: corners[i][k])
        for i, t in enumerate(vector):
            if i != root:
                delta = t - vector[root]
                actual *= abs(delta) if base is None else local_norm(delta, base)
                bound *= corners[i][k]
    require(actual <= bound, tag)
    return 1


def rectangle(a, b, c, height=8, rows=12):
    """Compare exact nearest-integer data with the boxes, in exponentiated coordinates."""
    tag = (a, b, c)
    grid = {(h, j): Fraction(a * c**j, b**h)
            for h in range(1, height + 1) for j in range(rows)}
    centers = {Fraction(round(t) * b**h, c**j)
               for (h, j), t in grid.items() if 4 * distance(t) < 1}
    hits = set()
    charged = set()
    records = []
    for xi in centers:
        u = max(h for h in range(1, height + 1) if xi.numerator % b**h == 0)
        v = min(j for j in range(rows) if c**j % xi.denominator == 0)
        lo = (Fraction(1, b**u), c**v, 4 * abs(a - xi))
        factor = 1 / prod(lo)
        hi = tuple(t * factor for t in lo)
        require(factor > 1 and hi[0] < 1, tag)
        records.append((xi, lo, hi))
        for j in range(v, rows):
            for h in range(u, 0, -1):
                z = Fraction(b**h, c**j)
                if z <= lo[2]:
                    break
                t = grid[h, j]
                require((h, j) not in hits and 4 * distance(t) < 1, tag)
                require(xi * c**j == round(t) * b**h, tag)
                hits.add((h, j))
                if j == v and v:
                    key = (h, j - 1)
                    require(key not in charged and 4*c*distance(grid[key]) >= 3, tag)
                    charged.add(key)
                if 4 * b * c * distance(t) < 1:
                    require(z > lo[2] * b * c, tag)
    require(hits == {key for key, t in grid.items() if 4*distance(t) < 1}, tag)
    for (_, lo, hi), (_, lo2, hi2) in combinations(records, 2):
        require(any(x >= z or w >= y for x, y, w, z in zip(lo, hi, lo2, hi2)), tag)
    if (b, c) == (2, 3):
        counts = {}
        for (h, j), t in grid.items():
            if 24 * distance(t) < 1:
                continue
            n = a * 3**j
            word = n ^ (2 * n)
            d = next(i for i in range(h) if word & (1 << (h - 1 - i)))
            require(d <= 3, (tag, h, j))
            key = (h - d, j)
            counts[key] = counts.get(key, 0) + 1
        require(max(counts.values()) <= 4, tag)
    lines = sum(line(records, Fraction(b + 1, 2 * b**h), tag) for h in range(1, height+1))
    return len(records), lines


def section(t, r):
    """Integrate the actual cross-section width by trapezoids at its break points."""
    def width(x):
        return max(0, min(r, r+t-x) - max(0, t-x))

    cuts = sorted({0, r} | {s for s in (t-r, t, r+t) if 0 < s < r})
    twice = sum((b-a)*(width(a)+width(b)) for a, b in zip(cuts, cuts[1:]))
    require(twice == (r+t)**2 - 3*t**2 + 3*max(0, t-r)**2 - max(0, t-2*r)**2,
            (t, r))


if __name__ == "__main__":
    trials = boxes = lines = sections = 0
    for b in range(2, 8):
        for c in range(2, 8):
            if gcd(b, c) != 1:
                continue
            for a in range(1, 65):
                if a % b:
                    count, tested = rectangle(a, b, c)
                    boxes += count
                    lines += tested
                    trials += 1
    for r in range(1, 22):
        for numerator in range(8*r + 2):
            section(Fraction(numerator, 4), r)
            sections += 1
    print(f"{trials} rectangles, {boxes} cubes, {lines} vertical sections, {sections} section areas checked.")
