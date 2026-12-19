"""Exact rational certificates for GAPS.md. Run with Python 3."""

from fractions import Fraction as F
from itertools import combinations, product
from math import ceil, gcd, lcm


def phi(x, y):
    if not y:
        return F(0)
    j = ceil(x / y)
    return (2*j*y - x) / (j*(j+1))


def corner(k, q, x, b):
    y, u = 1-b, x-k
    r = F(3, 25) if k == 6 else max(F(1, q), 1-x/(k+1), x/((k+1)*(k+2)))
    if k == 4:
        r = max(1-x/5, (2-x/6)/7)
    p = max(phi(x, b), (2*b-k*r)/(q-k+1))
    h = max(F(1, 2), k*r-(k-1)*p)
    a = h-b

    def upper(z):
        return max(phi(x, z), (z-a)/q)

    return (x, b, y, p, h, phi(x, y), upper(u), upper(1-2*b),
            max(0, 1-2*b-u), max(0, u-a), k*r-b)


def row(k, point, i, j):
    x, b, y, p, h, w, f, g, gap, small, budget = point
    m = (x-i*b)/j if j else h
    v = max(0, m-h, y-m)
    return [(k-1)*W + z <= budget
            for W in (w, p+v)
            for z in (W, f+v, f+gap, g+gap, small+v, small+gap)]


def cover(k, q, left, right, low, high, depth=0):
    corners = [corner(k, q, x, b)
               for x, b in product((left, right), (low, high))]
    # The same convex upper bound must pass at all four corners.
    choices = [(0, 0)]
    if k <= 9:
        choices.extend(product(range(9), range(7, 13)))
    for i, j in choices:
        tests = [row(k, point, i, j) for point in corners]
        if any(all(col) for col in zip(*tests)):
            return 1

    assert depth < 30
    if right-left >= high-low:
        mid = (left+right)/2
        return sum(cover(k, q, x, z, low, high, depth+1)
                   for x, z in ((left, mid), (mid, right)))
    mid = (low+high)/2
    return sum(cover(k, q, left, right, b, c, depth+1)
               for b, c in ((low, mid), (mid, high)))


def support(k, h, m, d):
    step = gcd(d, lcm(*range(1, 2*d//(m+1)+1)))
    if step == d:
        return
    seen = set()
    for nonzero in combinations(range(1, d), m-1):
        if gcd(*nonzero, d) > 1 or nonzero in seen:
            continue
        for u in range(1, d):
            if gcd(u, d) == 1:
                seen.add(tuple(sorted(u*c % d for c in nonzero)))
        reach = {0}
        for _ in range(h):
            reach = {(i+j) % d for i in reach for j in (0,)+nonzero}
            if len(reach) == d:
                break
        if len(reach) == d:
            continue
        if any(all((i+j) % d in reach for i in reach)
               for j in range(1, d) if d % j == 0):
            continue
        for t in range(step, d, step):
            if t not in reach:
                yield nonzero, t


def check_supports(k):
    count = 0
    for h, m in [(k, 3), (k, 4), (k-1, 3)]:
        for d in range((m-1)*h+2, ((m+1)*(k+3)+1)//2):
            if h < k and d*(k-3) >= k*(k+3):
                continue
            for c, t in support(k, h, m, d):
                count += 1
                if m == 3:
                    if d % 2:
                        assert c in {(1, 2), (1, d-1)}
                        assert (d-1)*(3-F(d, k+3))/3 <= k
                        assert (d//2)*(F(5, 2)-F(d, k+3)) <= k
                    else:
                        assert c in {(1, d//2+1), (1, d-1)} and t == d//2
                        assert d*(3-F(d, k+3))/4 <= k
                        assert h < k or 2-F(d, k+3) < F(1, 2)
                else:
                    assert (k, d, c, t) in {
                        (7, 23, (1, 2, 3), 22), (7, 23, (1, 2, 22), 15),
                        (8, 27, (1, 2, 26), 18), (8, 27, (1, 10, 19), 9),
                        (8, 27, (1, 10, 19), 18),
                        (9, 29, (1, 2, 3), 28), (9, 29, (1, 2, 28), 19),
                    }
    return count


if __name__ == "__main__":
    cells = cases = 0
    for k in range(7, 23):
        cases += check_supports(k)
        for q in (k+2, k+3):
            cross = F((k+1)*(q-1), q)
            for x, z in ((F(k), cross), (cross, F(k+1))):
                cells += cover(k, q, x, z, F(1, 4), F(1, 2))
    print("Rational rectangles:", cells)
    print("Residue cases:", cases)
    print("OK")
