"""Small rational check for the degree-six case of Ore-degree at most nine."""
from fractions import Fraction
from itertools import combinations, product


def weight(t):
    if t > 31:
        raise ValueError("outside the conflict-degree range")
    return Fraction(3, 107 - 3*t) if t >= 24 else Fraction()


def f(d):
    return (d - 1) * (9 - d)


def contribution(k, s, t, p, q, r, common):
    # A red edge from the center of degree s to an end of degree d.
    if (common and not r) or (not common and not p):
        return Fraction()
    best = Fraction()
    for d in range(3, 10 - s):
        bound = f(s) + f(d) - k*(6 - s)
        if common:
            if d + t > 9:
                continue
            bound -= (9 - d - t) + k + r - 1
        else:
            if d < q + 1:
                continue
            bound -= q*max(0, t - d) + q*(p - 1)
        best = max(best, weight(bound))
    return best


def scan(k):
    for s in range(3, 7):
        for t in range(3, s + 1):
            if s + t < 7 + 2*k:
                continue
            for r in range(t - k + 1):
                for p in range(s - k - r + 1):
                    for q in range(t - k - r + 1):
                        a = contribution(k, s, t, p, q, r, False)
                        b = contribution(k, t, s, q, p, r, False)
                        if (p and not a) or (q and not b):
                            continue
                        c = contribution(k, s, t, p, q, r, True)
                        d = contribution(k, t, s, q, p, r, True)
                        yield p*a + q*b + r*(c+d), (s, t, p, q, r)


def boundary_checks():
    for a in range(2, 8):
        for b in range(2, 10 - a):
            bound = a + b - 3 + (a - 2)*(8 - a) + (b - 2)*(8 - b)
            if bound > 23:
                raise RuntimeError(("parallel edges", a, b))

    parts = [0]*3 + [1, 1, 2, 2, 3, 3, 4, 4]
    vertices = range(len(parts))
    edges = {frozenset((i, j)) for i, j in combinations(vertices, 2)
             if (parts[i] - parts[j]) % 5 in (1, 4)}
    degree = [sum(i in e for e in edges) for i in vertices]
    ore = max(sum(degree[x] for x in e) for e in edges)
    if len(edges) != 24 or ore != 9:
        raise RuntimeError("incorrect blow-up")
    for e, f in combinations(edges, 2):
        if not (e & f or any(frozenset(pair) in edges for pair in product(e, f))):
            raise RuntimeError(("missing conflict", e, f))


if __name__ == "__main__":
    boundary_checks()
    if (7*weight(27) > weight(24) + weight(25) + 6*weight(27)
            or 4*weight(25) > weight(24) + weight(25) + 2*weight(27)):
        raise RuntimeError("one-spoke estimate")
    for k in range(1, 7):
        outside = max(2, 6-k)*weight(29)
        if k <= 2:
            best, args = max(scan(k))
            if best != {1: Fraction(129, 130), 2: Fraction(261, 455)}[k]:
                raise RuntimeError(("unexpected maximum", k, best))
            print("Common centers", k, best, args)
            outside = best if k == 1 else max(best, 5*weight(29))
        near = (k+7)*weight(27) + weight(28)
        if k == 1:
            near = weight(24) + weight(25) + weight(28) + 6*weight(27)
        print("Spokes", k, "near", near, "outside", outside, "sum", near + outside)
        if near + outside >= 2:
            raise RuntimeError("insufficient bound")
