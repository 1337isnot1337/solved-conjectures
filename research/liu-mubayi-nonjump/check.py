"""Exact cross-checks for the tree and the shrinking-tail construction. Python 3."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import prod


def scalars():
    g = Q(1, 15)

    def A(t):
        return g - max(t - Q(1, 5), 0)**2 / Q(10)

    def U(t):
        return t * (1-t)**2 / 4 + (g - 9*t/(100*(1+9*t))) * (1-t)**3

    def V(t, bound=g):
        return 3*t*(1-t)**2/8 + bound*(1-t)**3/4

    # Each cleared expression has degree at most d. Equality at d+1 distinct
    # points checks the polynomial identity, including the displayed factors.
    rows = [
        (U, 0, 1, 93750, [0, 750, 675, 1190, 1004]),
        (U, 1, 5, 46875, [502, 7660, 36600, 64100, 1250]),
        (V, 0, 1, 15000, [750, 1275, 720, 152]),
        (V, 1, 5, 1875, [19, -75, 255, 5]),
    ]
    for f, l, r, mult, coeffs in rows:
        d = 4 if f is U else 3
        for w in range(d+1):
            t = Q(l+r*w, 5*(1+w))
            p = (A(t)-f(t)) * (1+9*t if f is U else 1)
            assert mult*(1+w)**d*p == sum(c*w**i for i, c in enumerate(coeffs))
    assert 75**2 < 4*19*255
    q, lo, r = Q(9, 20), Q(7, 20), Q(37, 100)
    test = V(q, Q(3, 64))
    assert test == Q(108537, 2048000)
    margin = Q(1, 100000)
    assert test + Q(3, 4)*(q*(1-q) - lo*(1-lo)) - g == Q(8171, 6144000) > margin
    assert test + Q(3, 4)*(q*(1-q) - r*(1-r)) - V(lo) == Q(115703, 30720000) > margin
    assert lo**2/16*(r/2 - 3*g*(1-r) - 4*(g-Q(3, 64))*(1-r)) > margin
    assert lo/4 > Q(1, 12) and r / (3*(1-r)/4) > Q(3, 4)
    z = Q(11, 40)
    value = z*(1-z)**2/2 - Q(116, 405)*z**3
    slope = (1-z)*(1-3*z)/2 - Q(116, 135)*z**2
    assert slope == -Q(667, 432000)
    assert value - z*slope == Q(1729937, 25920000) < Q(11, 162)
    assert 2*(1-1/(10+Q(90, 29))) == Q(351, 190) < Q(37, 20)
    d = Q(47, 25)
    assert 2*(1-1/(15+Q(45, 37))) == Q(563, 300) < d
    assert Q(2, 9)*(d+(Q(27, 4)-3*d)**2/27) == Q(57769, 135000) < Q(3, 7) < Q(4, 9)


def value(edges, w):
    return sum((w[i]*w[j]*w[k] for i, j, k in edges), Q(0))


def mass(w, vertices):
    return sum((w[i] for i in vertices), Q(0))


def cone(apex, parts):
    return [(apex, u, v) for p, q in combinations(parts, 2) for u, v in product(p, q)]


def simple(edges):
    sets = {frozenset(e) for e in edges}
    assert len(edges) == len(sets) and all(len(e) == 3 for e in sets)


def selector(depth):
    # Binary heap indexing starts with 1. Use strings for vertices off the tree.
    nodes = list(range(1, 2**(depth+1)))
    groups, tree = {}, []
    for i in reversed(nodes):
        left = groups.get(2*i, [])
        right = groups.get(2*i+1, [])
        groups[i] = [i] + left + right
        tree.extend((i, a, b) for a, b in product(left, right))
        for child in (left, right):
            tree.extend((i, child[0], j) for j in child[1:])
    singles = [f"s{i}" for i in range(10)]
    edges = tree + cone("z", [[j] for j in singles] + [[1], nodes[1:]])
    simple(edges)
    w = {v: Q((i*13+5) % 19 + 1, 101) for i, v in enumerate(nodes + singles + ["z"])}
    # Check the local replacement identity against the entire expanded graph.
    for i, group in groups.items():
        if len(group) < 2:
            continue
        inside = [e for e in tree if e[0] in group]
        parent = i//2 if i > 1 else "z"

        def outside(x):
            return value(edges, x) - value(inside, x) - x[parent]*x[i]*(mass(x, group)-x[i])

        y = w.copy()
        y[i], y[group[-1]] = w[group[-1]], w[i]
        assert outside(w) == outside(y)
    return w


def split_graph(n, h, balanced):
    selector_weights = selector(3)
    # The old graph consists of a cone and h nested pairs with designated leaf 0.
    cells = list(range(2*h+1))
    outside = list(range(2*h+1, 2*h+17))
    old = cone(outside[0], [[i] for i in outside[1:]] + [cells])
    old.extend((2*i-1, 2*i, j) for i in range(1, h+1) for j in range(2*i-1))
    clones = {i: [(i, 0), (i, 1)] for i in cells[1:]+outside}
    left = {pair[0] for pair in clones.values()}
    L = [("L", i) for i in range(n+1)]
    R = [[("R", i)] for i in range(n)] + [[("end", j) for j in range(3)]]
    clones[0] = L + sum(R, [])
    left.update(L)
    w = selector_weights.copy()
    Y = Q(1, 7)
    tail = Y / 2**(n+1)
    for i in cells[1:]+outside:
        w[i, 0] = w[i, 1] = Q(i+1, 1003)
    for i in range(n):
        w[L[i]] = w[R[i][0]] = tail * 2**(n-1-i)
    w[L[-1]] = tail
    for e in R[-1]:
        w[e] = tail/3
    assert mass(w, clones[0]) == Y
    vertices = set(w) - set(selector_weights)
    if not balanced:
        w[L[0]] += tail
        w[R[0][0]] -= tail/2
        w[clones[outside[0]][1]] *= 2
    cuts = {v: left for v in selector_weights}
    for i in range(n):
        cuts[2*i+2] = (left - {L[i]}) | set(R[i])
        cuts[2*i+3] = (left - {L[i]}) | set(sum(R[i+1:], []))
        assert (mass(w, cuts[2*i+2]) - mass(w, cuts[2*i+3])
                == mass(w, R[i]) - mass(w, sum(R[i+1:], [])))
    lifted = [e for edge in old for e in product(*(clones[i] for i in edge))]
    cross = [(v, x, y) for v, side in cuts.items() for x, y in product(side, vertices-side)]
    simple(lifted + cross + [tuple(R[-1])])
    a, b = sum(selector_weights.values()), mass(w, vertices)
    loss = sum(w[v]*(mass(w, side)-b/2)**2 for v, side in cuts.items())
    assert (loss == 0) == balanced
    assert value(cross, w) == a*b*b/4-loss
    assert value(lifted, w) == value(old, {i: mass(w, c) for i, c in clones.items()})
    assert prod(w[v] for v in R[-1]) == tail**3/27


def intervals():
    # Further inequalities for trees with stops. All decimals in the proof
    # are exact, in particular the two child mass bounds.
    g = Q(1, 15)
    t, r, p, q = Q(43, 100), Q(45, 100), Q(24, 100), Q(29, 100)
    half = Q(1, 2)
    s, y = 1 - t, 1 - r

    def H(z):
        return Q(5, 12)*z*(1-z)**2

    def A(z):
        return g - max(z-Q(1, 5), 0)**2 / Q(10)

    for l, h, M, row in [(0, 1, 300, (20, 35, 20, 4)), (1, 5, 375, (5, -25, 51, 1))]:
        for w in range(4):
            z = Q(l+h*w, 5*(1+w))
            assert M*(1+w)**3*(A(z)-H(z)) == sum(c*w**j for j, c in enumerate(row))
    assert 25**2 < 4*5*51
    assert H(half) == Q(5, 96) > Q(3, 64)
    for lo, T, cap in [(Q(3, 4), t, Q(63, 100)), (Q(11, 10), r, s)]:
        lhs = lo*(1-2*T)
        f = (1-T)*(3*T-1)
        assert lhs > f*Q(3, 8) + 3*cap**2*Q(7, 16)*g
        assert lhs > f*Q(5, 12)
    assert (g-Q(3, 64))*s / (t/2-3*g*s) < Q(34, 100)**2
    assert t/(Q(67, 100)*s) > Q(11, 10)
    low, high = Q(48, 1000), Q(57, 1000)
    assert low < H(half) < H(r) < high
    assert 3*half**3/8 + 3*half**3/256 > low
    assert 3*r*y**2/8 + g*y**3/4 < high
    diff = (half*(half-r)**2+3*y*(high-low)/4)/(r/2-3*y*high)
    assert diff < Q(1, 25)
    assert half*(1-Q(1, 25))/2 >= p and y*(1+Q(1, 25))/2 <= q
    assert half**2*(t/24-s/60) >= Q(1, 500)
    assert 1 > 2*p**3 > q**3
    # One explicit sufficient first depth, independent of the parent parameter.
    J = 300
    m = (2**(J+1)) // (J+1)**2
    assert g*q**(3*(J-1)) <= Q(1, 500*12**3)*m*p**(3*J)

    lower = 2*Q(9, 10) + 27*Q(3, 64)*Q(2, 15)**3
    assert lower == Q(1803, 1000) > max(27*g, Q(1729937, 960000))
    upper = 2*(1-1/(8+Q(90, 29)))
    assert upper == Q(293, 161)
    assert Q(2, 5) < 2*lower/9 < 2*upper/9 < Q(81, 200)
    y = Q(10, 11)
    assert (1-y)*y**2/4+g*y**3 == Q(25, 363) < Q(2, 27)
    y = Q(3, 4)
    assert (1-y)*y**2/3+y**3/27 == Q(1, 16) < Q(2, 27)
    assert Q(8, 81) > Q(2, 27)


def stop_test():
    # Replace a continuing subtree by a cone with six leaves at equal mass.
    # Expand all triples anew after the replacement, including ancestor links.
    def expand(path, depth, stop):
        if path == stop:
            leaves = [path + str(i) for i in range(2, 8)]
            return [path] + leaves, [(path, a, b) for a, b in combinations(leaves, 2)]
        if depth == 0:
            return [path], []
        l, el = expand(path+"0", depth-1, stop)
        r, er = expand(path+"1", depth-1, stop)
        edges = el + er + [(path, a, b) for a, b in product(l, r)]
        for child in [l, r]:
            edges.extend((path, child[0], v) for v in child[1:])
        return [path]+l+r, edges

    nodes, edges = expand("", 5, None)
    w = {v: Q(1, 4**len(v)) * (Q(1, 2) if len(v) < 5 else 1) for v in nodes}
    assert sum(w.values()) == 1
    simple(edges)
    for stop in ("0", "11", "010", "1111"):
        new, after = expand("", 5, stop)
        simple(after)
        y = {v: w[v] for v in new if v in w}
        missing = 1-sum(y.values())
        for v in new:
            if v not in w:
                y[v] = missing/6
        m = mass(w, [v for v in nodes if v.startswith(stop)])
        assert sum(y.values()) == 1 and w[stop] == m/2
        outside = [e for e in edges if not e[0].startswith(stop)]
        new_outside = [e for e in after if not e[0].startswith(stop)]
        assert value(outside, w) == value(new_outside, y)
        assert value(after, y)-value(edges, w) >= m**3/500


if __name__ == "__main__":
    scalars()
    intervals()
    stop_test()
    for args in product((1, 3, 6), (0, 2), (True, False)):
        split_graph(*args)
    print("Scalar identities, interval margins, subtree replacements, stops and 12 split graphs passed.")
