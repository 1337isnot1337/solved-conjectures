"""Exact finite arithmetic for the class bound in the proof."""
from itertools import combinations_with_replacement


def square_bounds(n, k, total):
    """Bound sum of squares of n entries k-2u summing to total.

    The u's are nonnegative integers. They count incidents with a family
    of triangles, so their sum is a multiple of three.
    """
    difference = n*k - total
    if difference < 0 or difference % 6 or total < n*(k % 2):
        return None
    if k == 1:
        return n, n
    u = difference // 2
    q, r = divmod(u, n)
    lo = (n-r)*(k-2*q)**2 + r*(k-2*q-2)**2
    q, r = divmod(u, k//2)
    hi = q*(k % 2) + (n-q)*k*k - 4*r*(k-r)
    return lo, hi


def profiles():
    """m, low count, high count, cut size, possible two-red triangle counts."""
    for m in range(2, 7):
        h = m + 1
        for a in range(h, 9*h+1, 14):
            b = 99-a
            wedge = a*m*(14-m) + b*h*(14-h)
            for s in range(2, min(a*(14-m), b*h)+1, 2):
                if (wedge-s) % 4 or (wedge-3*s) % 7:
                    continue
                low = square_bounds(a, 14-m, s)
                high = square_bounds(b, h, s)
                if not low or not high:
                    continue
                moment = 29*s - 2*a*b
                if not low[0]+high[0] <= moment <= low[1]+high[1]:
                    continue
                if (moment-low[0]-high[0]) % 8:
                    continue

                # V high monochromatic red triangles, R low ones.
                v = (b*h-s)//6
                d1, d2, d3 = [a*m**j + b*h**j for j in (1, 2, 3)]
                values = []
                for r in range(a*m//6+1):
                    if (a*m-6*r) % 2:
                        continue
                    x = (a*m-6*r)//2
                    y = s//2-x
                    if 2*x < a*(m % 2) or 2*y < b*((14-h) % 2):
                        continue
                    if (b*(14-h)-2*y) % 6 or 2*y > b*(14-h):
                        continue
                    trace = d3 + 3*d2 - 6*(r+v)
                    mixed = (-3*d3 + (6*m+4)*x + 18*(m*r+h*v)
                             - 3*d2 + 3*d1 - s)
                    if (3*trace-mixed) % 7 == 0:
                        values.append(x)
                if values:
                    yield (m, a, b, s, tuple(values))


def check():
    for m in range(2, 7):
        upper = (14-m)*(13-m)//2
        assert all(121*n > (98-m)*(2*n-77+7*(m+2))
                   for n in range(1, upper+1))
    rows = list(profiles())
    sizes = [(a*m+b*(m+1))//2 for m, a, b, _, _ in rows]
    for size, row in zip(sizes, rows):
        print(size, row)
    assert min(sizes)*4 > 693
    # With three classes, any class containing over half the graph
    # would be at least 693-max(sizes) edges.
    assert 693-max(sizes) + 2*min(sizes) > 693
    triples = []
    for ids in combinations_with_replacement(range(len(rows)), 3):
        if sum(sizes[i] for i in ids) != 693:
            continue
        cut = sum(rows[i][3] for i in ids)
        max_two_red = sum(max(rows[i][4]) for i in ids)
        triples.append((tuple(sizes[i] for i in ids), cut, max_two_red))
        assert cut % 4 or cut > 4*max_two_red
    print("Size triples, total cuts, sum of maxima:", triples)


if __name__ == "__main__":
    check()
