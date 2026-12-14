"""Exact finite comparisons for expanding-bases.md, independent of tile methods."""

from bisect import bisect_left

S = 1 << 72


def root(f):
    """Bracket the simple root in (1,2) at fixed-point scale S."""
    l, u = S, 2 * S
    while u - l > 1:
        x = (l + u) // 2
        if f(x) < 0:
            l = x
        else:
            u = x
    if not f(l) < 0 < f(u):
        raise ValueError("root bracket")
    return l, u


def prefixes(q, b, n):
    """Enclose every normalized word by rounding each inverse digit map out."""
    l, u = q
    points = [(0, 0)]
    for _ in range(n):
        points = [((x + a*S)*S // u, -(-(y + a*S)*S // l))
                  for a in range(b) for x, y in points]
    points.sort()
    if any(y >= z for (_, y), (z, _) in zip(points, points[1:])):
        raise ValueError("overlapping enclosures")
    return points


def plateau(b, n):
    # At q = sqrt(b) the infinite sum is U + q V for independent
    # uniforms on [0,1]. Its density on [1,q] is exactly 1/q.
    l, u = root(lambda x: x*x - b*S*S)
    points = prefixes((l, u), b, n)
    left, right = zip(*points)
    windows = 0
    for j in range(3, 11):
        h = S >> j
        for a in range(S, l - h + 1, h):
            low = bisect_left(right, a+h) - bisect_left(left, a)
            high = bisect_left(left, a+h) - bisect_left(right, a)
            # The reference count lies in [b^n h/u, b^n h/l].
            if (low+8)*l < b**n*h or (high-8)*u > b**n*h:
                raise ValueError("plateau discrepancy exceeds eight")
            windows += 1
    return windows


def cubic(n, above):
    # q^3 = q + 2 below the golden ratio, q^3 = q^2 + 2 above it.
    l, u = root(lambda x: x**3 - (x*x*S if above else x*S*S) - 2*S**3)
    points = prefixes((l, u), 2, n)
    if above:
        # x = 1/(q^2-1) is the value of (01) repeated.
        a = S**3 // (u*u-S*S)
        b = -(-S**3 // (l*l-S*S))
        gap = min(max(a-y, x-b) for x, y in points)
        if 20*gap*l**n <= S**(n+1):
            raise ValueError("forced gap")
    else:
        # Include both gaps straddling the two edges of the test interval.
        if not points[-1][0] > S:
            raise ValueError("window outside spectrum")
        for (x, y), (z, w) in zip(points, points[1:]):
            if (z-y)*2**n*100 < S:
                raise ValueError("spacing")
            if y <= S and 2*z >= S and (w-x)*2**n > 40*S:
                raise ValueError("covering")


if __name__ == "__main__":
    for b, n in [(2, 16), (3, 10)]:
        print(f"sqrt({b}), n={n}: {plateau(b, n)} windows")
    for n in (8, 12, 16):
        for above in (False, True):
            cubic(n, above)
        print(f"both cubic tests passed at n={n}")
