"""Finite checks for the cube-section proof. Run with Python 3.12+."""

from fractions import Fraction
from itertools import combinations
from math import gcd, prod


def require(condition, context):
    if not condition:
        raise ValueError(context)


def distance(t):
    return abs(t - round(t))


def rectangle(a, b, c, height=8, rows=12):
    """Compare exact nearest-integer data with the boxes, in exponentiated coordinates."""
    tag = (a, b, c)
    grid = {(h, j): Fraction(a * c**j, b**h)
            for h in range(1, height + 1) for j in range(rows)}
    centers = {Fraction(round(t) * b**h, c**j)
               for (h, j), t in grid.items() if 4 * distance(t) < 1}
    hits = set()
    charged = set()
    boxes = []
    for xi in centers:
        u = max(h for h in range(1, height + 1) if xi.numerator % b**h == 0)
        v = min(j for j in range(rows) if c**j % xi.denominator == 0)
        lo = (Fraction(1, b**u), c**v, 4 * abs(a - xi))
        factor = 1 / prod(lo)
        hi = tuple(t * factor for t in lo)
        require(factor > 1 and hi[0] < 1, tag)
        boxes.append((lo, hi))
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
    for (lo, hi), (lo2, hi2) in combinations(boxes, 2):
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
    return len(boxes)


def section(t, r):
    """Integrate the actual cross-section width by trapezoids at its break points."""
    def width(x):
        return max(0, min(r, r+t-x) - max(0, t-x))

    cuts = sorted({0, r} | {s for s in (t-r, t, r+t) if 0 < s < r})
    twice = sum((b-a)*(width(a)+width(b)) for a, b in zip(cuts, cuts[1:]))
    require(twice == (r+t)**2 - 3*t**2 + 3*max(0, t-r)**2 - max(0, t-2*r)**2,
            (t, r))


if __name__ == "__main__":
    trials = boxes = sections = 0
    for b in range(2, 8):
        for c in range(2, 8):
            if gcd(b, c) != 1:
                continue
            for a in range(1, 65):
                if a % b:
                    boxes += rectangle(a, b, c)
                    trials += 1
    for r in range(1, 22):
        for numerator in range(8*r + 2):
            section(Fraction(numerator, 4), r)
            sections += 1
    print(f"{trials} rectangles, {boxes} cubes, {sections} section areas checked.")
