"""Dyadic Bernstein certificate for the chain construction. Only exact arithmetic."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import lcm

g = F(11, 200)
L = F(1321, 24000)
U = F(331, 6000)
one = (F(0), F(1))
breaks = (F(0), F(1, 5), F(1, 4), F(1))
boxes = list(zip(breaks, breaks[1:]))


def h(t):
    return t * (1 - t)


def stop(t):
    return t * (1 - t)**2 / 4 + (1 - t)**3 * F(91, 2187)


def envelope(t):
    if t <= F(1, 5):
        return g
    if t <= F(1, 4):
        return g + (5*t - 1)*4*(stop(F(1, 4)) - g)
    return stop(t)


def internal(t, r, p, a):
    return (1 - t)**2 * (t*h(r) + (1 - t)*(r*(1-r)**2*p + (1-r)**3*a))


def bernstein(func, box):
    """Pass from the grid values to scaled Bernstein coefficients axis by axis."""
    grid = [[lo + (hi-lo)*i/3 for i in range(4)] for lo, hi in box]
    values = [func(*pt) for pt in product(*grid)]
    den = lcm(*(x.denominator for x in values))
    a = [int(x * den) for x in values]
    n = len(a)//4
    for _ in box:
        b = []
        for i in range(n):
            e, f, g0, h0 = a[i::n]
            b.extend((6*e, -5*e+18*f-9*g0+2*h0,
                      2*e-9*f+18*g0-5*h0, 6*h0))
        a = b
    return a


def halve(a):
    """Subdivide along the first axis and move that axis to last place."""
    left, right = [], []
    n = len(a)//4
    for i in range(n):
        p, q, r, s = a[i::n]
        mid = p + 3*q + 3*r + s
        left.extend((8*p, 4*(p+q), 2*(p+2*q+r), mid))
        right.extend((mid, 2*(q+2*r+s), 4*(r+s), 8*s))
    return left, right


def verify(label, func, domains, strict=False):
    leaves = Counter()
    for box in domains:
        stack = [(bernstein(func, box), 0)]
        while stack:
            a, d = stack.pop()
            if min(a) >= int(strict):
                leaves[d] += 1
            else:
                if d > 24:
                    raise ValueError("Uncertified box", label, box, d)
                stack.extend((b, d+1) for b in halve(a))
    print(label, sum(leaves.values()), max(leaves), flush=True)


def layer(t, r, u):
    return envelope(t) - internal(t, r, h(u), envelope(u))


def upper(t, r, u):
    return t*F(1, 4) + (1-t)*F(91, 2187) - (t*h(r)+(1-t)*(r*(1-r)**2*h(u)+(1-r)**3*envelope(u)))


def outer(s, q, t, r, a):
    return (1-s)**2*s*(h(q)+(1-q)**2*(1-t)*r/4) + q*(1-s)*s**2*h(t) + s**3*a


def high(s, q, t):
    return L - outer(s, q, t, F(1), envelope(t))


def low(s, q, t, r):
    return outer(s, q, t, r, internal(t, r, F(1, 4), g))


def expand_chain(n, seed):
    """Construct all edges independently, including the 54 terminal clones."""
    words = list(product(range(3), repeat=3))
    edges = []
    for a, b, d in combinations(range(27), 3):
        for column in zip(words[a], words[b], words[d]):
            if len(set(column)) == 1:
                continue
            if len(set(column)) == 3:
                edges.extend(product(*[(2*i, 2*i+1) for i in (a, b, d)]))
            break
    assert len(edges) == 8 * 819
    edges.extend((54, a, b) for a in range(0, 54, 2) for b in range(1, 54, 2))

    def weight(i):
        return 1 + (seed*i*i + 3*seed*i) % 31

    weights = [weight(i) for i in range(55)]
    # At equal weights on all clones the maximum at fixed root is attained.
    weights[:54] = [1] * 54
    total = sum(weights)
    t = F(weights[54], total)
    value = stop(t)
    for _ in range(n + 1):
        x = len(weights)
        edges.extend((x, x+1, i) for i in range(x))
        edges.extend((x, x-1, i) for i in range(x-1))
        weights.extend((weight(x), weight(x+1)))
        new_total = total + weights[x] + weights[x+1]
        r = F(weights[x], total + weights[x])
        u, t = t, F(weights[x+1], new_total)
        value = internal(t, r, h(u), value)
        total = new_total
    X = len(weights)
    edges.extend((X, a, i) for i in range(X) for a in (X+1, X+2))
    edges.extend((X, X-1, i) for i in range(X-1))
    edges.append((X+1, X+2, X-2))
    weights.extend((weight(X), weight(X+1), weight(X+1)))
    s = F(total, sum(weights))
    q = F(weights[X], sum(weights[X:]))
    want = outer(s, q, t, r, value)
    assert all(len(set(e)) == 3 for e in edges)
    assert len(edges) == len({tuple(sorted(e)) for e in edges})
    direct = sum(weights[i]*weights[j]*weights[k] for i, j, k in edges)
    assert F(direct, sum(weights)**3) == want


def scalar_checks():
    s, q, t, r, u = F(13, 25), F(29, 48), F(21, 50), F(1, 2), F(9, 20)
    value = internal(t, r, h(u), u*(1-u)**2/4)
    assert outer(s, q, t, r, value) == F(27523557628697, 500000000000000) > L
    assert stop(F(1, 4)) < g < L < U < F(1, 18)
    t = F(2, 5)
    assert t*(1-t)**2/4 + (1-t)**3/32 + (h(t)-F(3, 16))/4 - g == F(7, 8000)
    assert 1/(27*(1-4*g)**2) == F(2500, 41067) < F(1, 16)
    for t in (F(1, 4), F(1)):
        assert t/4+(1-t)*F(9, 256) > 4*t/25+(1-t)/16

if __name__ == "__main__":
    scalar_checks()
    for depth in (0, 1, 5):
        for seed in (0, 7, 13):
            expand_chain(depth, seed)
    print("Scalar checks and nine edge expansions passed.")
    print("Inequality, number of final boxes and maximum depth")
    verify("base", lambda t: envelope(t)-stop(t), [(i,) for i in boxes])
    verify("chain", layer, [(b, one, c) for b in boxes[:2] for c in boxes])
    verify("end", lambda r, u: upper(F(1, 4), r, u), [(one, c) for c in boxes], True)
    verify("high", high, [((F(3, 4), F(1)), one, c) for c in boxes], True)
    p = ((F(0), F(3, 4)), one, one)
    verify("global", lambda *v: U-low(*v), [p+(one,)], True)
    verify("small", lambda *v: L-low(*v), [p+((F(0), F(1, 5)),)], True)
    verify("last", lambda s, q, t: L-low(s, q, t, F(1)), [p], True)
