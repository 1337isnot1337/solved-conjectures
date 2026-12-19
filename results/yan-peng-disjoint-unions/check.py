"""Finite rational checks for PROOF.md, independent of its limiting estimates."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import comb, factorial, prod
from random import Random


def clique(n, r):
    return prod(1 - F(i, n) for i in range(r))


def missing_sum(edges, z):
    return sum(cost * prod(z[i] for i in e) for e, cost in edges.items())


def complement(z):
    return tuple(1 - x for x in z)


def distribution(start, costs):
    """All outcomes of the two-coordinate rounding in Section 3."""
    states = {tuple(start): F(1)}
    done = defaultdict(F)
    while states:
        new = defaultdict(F)
        for z, probability in states.items():
            active = [i for i, x in enumerate(z) if 0 < x < 1]
            if not active:
                done[frozenset(i for i, x in enumerate(z) if x)] += probability
                continue
            i = active[0]
            if len(active) == 1:
                for value, mass in [(1, z[i]), (0, 1 - z[i])]:
                    other = list(z)
                    other[i] = F(value)
                    new[tuple(other)] += probability * mass
                continue
            j = active[1]
            ratio = F(costs[i], costs[j])
            high = min(1 - z[i], z[j] / ratio)
            low = min(z[i], (1 - z[j]) / ratio)
            for step, mass in [(high, low), (-low, high)]:
                other = list(z)
                other[i] += step
                other[j] -= step * ratio
                new[tuple(other)] += probability * mass / (high + low)
        states = new
    return done


def check_law(z, costs):
    law = distribution(z, costs)
    assert sum(law.values()) == 1
    expected = sum(v * x for v, x in zip(costs, z))
    vertices = range(len(z))
    for selected in law:
        assert abs(sum(costs[i] for i in selected) - expected) <= max(costs)
        if set(costs) == {1} and expected.denominator == 1:
            assert len(selected) == expected
    for size in range(len(z) + 1):
        for t in combinations(vertices, size):
            hit = sum(mass for s, mass in law.items() if s.issuperset(t))
            miss = sum(mass for s, mass in law.items() if s.isdisjoint(t))
            assert hit <= prod(z[i] for i in t)
            assert miss <= prod(1 - z[i] for i in t)
            if size == 1:
                assert hit == z[t[0]]
    return law


def check_rounding():
    rng = Random(1865)
    tests = 0
    for n in range(4, 8):
        for _ in range(5):
            w = [F(rng.randint(1, 11), 7) for _ in range(n)]
            z = [F(rng.randint(1, 6), 7) for _ in range(n)]
            law = check_law(z, w)
            costs = [F(rng.randint(-6, 6), 5) for _ in range(n)]
            mean = sum(c * x for c, x in zip(costs, z))
            var = sum(v * (sum(costs[i] for i in s) - mean)**2
                      for s, v in law.items())
            assert var <= 2 * sum(c*c*x*(1-x) for c, x in zip(costs, z))
            edges = {e: F(rng.randint(0, 10), 11) for e in combinations(range(n), 3)}
            degrees = [sum(k for e, k in edges.items() if i in e) for i in range(n)]
            bound = 2 * sum(c*c*x*(1-x) for c, x in zip(degrees, z))
            for rev in (False, True):
                initial = missing_sum(edges, complement(z) if rev else z)
                positive = 0
                for s, mass in law.items():
                    values = [int((i in s) != rev) for i in range(n)]
                    positive += mass * max(0, missing_sum(edges, values) - initial)**2
                assert positive <= bound
            tests += 1
    return tests


def check_scores(r, g, costs, p):
    q = 1 - p
    n = len(g)
    sides = [[p]*n, [q]*n]

    def score(k):
        z = sides[k]
        return (sum(v*x for v, x in zip(g, z))
                - (p, q)[k]**(2-r) * missing_sum(costs, z))

    def slope(k, i):
        old = sides[k][i]
        sides[k][i] = F(1)
        one = score(k)
        sides[k][i] = F(0)
        zero = score(k)
        sides[k][i] = old
        return one - zero

    initial = score(0), score(1)
    while True:
        shared = [i for i in range(n) if sides[0][i] and sides[1][i]]
        if len(shared) < 2:
            break
        i, j = shared[:2]
        bad = next(((k, t) for t in (i, j) for k in (0, 1)
                    if slope(k, t) <= 0), None)
        if bad is not None:
            k, t = bad
            sides[k][t] = F(0)
            continue
        ratio = slope(0, i) / slope(0, j)
        if ratio*slope(1, j) >= slope(1, i):
            step = min(sides[1][i], sides[0][j]/ratio)
        else:
            step = -min(sides[0][i], sides[1][j]/ratio)
        for k in (0, 1):
            sides[k][i] += (-1)**k * step
            sides[k][j] -= (-1)**k * ratio * step
        assert score(0) >= initial[0] and score(1) >= initial[1]
    for k in (0, 1):
        for i in range(n):
            if sides[k][i] and not sides[1-k][i]:
                sides[k][i] = F(slope(k, i) > 0)
    if shared:
        i = shared[0]
        sides[0][i] = F(0)
        sides[1][i] = F(slope(1, i) > 0)
    assert all(x + y <= 1 and {x, y} <= {0, 1} for x, y in zip(*sides))
    assert score(0) >= initial[0] - 1 and score(1) >= initial[1]


def score_examples():
    rng = Random(1648)
    count = 0
    for r in range(3, 7):
        for _ in range(14):
            n = r + 2
            w = [F(rng.randint(1, 19), 8) for _ in range(n)]
            g = [v*(2-v) for v in w]
            costs = {e: F(rng.randint(0, 7), 200)
                     for e in combinations(range(n), r)}
            check_scores(r, g, costs, F(rng.randint(1, 5), 9))
            count += 1
    return count


def exact_terms(r, n, parts, a, epsilon):
    """Complete parts with a split vertex, including exact equality and tiny masses."""
    c = comb(r, 2)
    w = [F(n, parts)]*(parts - 1)
    w.extend([epsilon, F(n, parts) - epsilon])
    vertices = range(len(w))
    cliques = list(combinations(vertices, r))
    missing = [e for e in cliques if parts-1 in e and parts in e]
    ell = {e: F(factorial(r), c*n**(r-2))*prod(w[i] for i in e)
           for e in missing}
    d = [sum(v for e, v in ell.items() if i in e) for i in vertices]
    m = [v*(1-v) for v in w]
    g = [v+u for v, u in zip(w, m)]
    total = sum(m)
    z = [a*x/(n+total) for x in g]
    assert sum(z) == a and max(z) <= F(a, n)
    distinct = sum(prod(w[i] for i in e) for e in cliques)*F(factorial(r), n**r)
    prob = distinct - sum(ell.values())*F(c, n**2)
    assert prob == clique(parts, r)
    gain = F(n*n, c)*(prob - clique(n, r))
    err = F(n*n, c)*(distinct - clique(n, r)) - total
    assert gain == total - sum(ell.values()) + err
    local_errors = []
    for i, wi in enumerate(w):
        link = sum(prod(w[j] for j in e if j != i) for e in cliques if i in e)
        link *= F(factorial(r-1), n**(r-1))
        error = (link - clique(n, r) - (r-1)*(1-wi)/n
                 - F(comb(r-1, 2), n*n)*total)
        local_errors.append(F(r*n, c)*wi*error)
        assert d[i] == F(r*n, c)*wi*(link - prob)
        assert d[i] == (2*m[i]+wi*((r-2)*total-r*gain)/n
                        + F(r*n, c)*wi*error)
        assert g[i]*(1-wi**2) == 2*m[i]+m[i]**2
    law = check_law(z, [1]*len(z))
    first = 0
    for selected, mass in law.items():
        cover = sum(v for e, v in ell.items() if not selected.isdisjoint(e))
        overlap = sum(v*comb(len(selected.intersection(e)), 2)
                      for e, v in ell.items())
        assert cover >= sum(d[i] for i in selected) - overlap
        s = sum(w[i] for i in selected)
        t = a-s
        first += mass*sum(1-w[i]**2 for i in selected)
        ma = sum(m[i] for i in selected)
        remaining = [e for e in cliques if selected.isdisjoint(e)]
        b = n-s
        unbroken = sum(prod(w[i] for i in e) for e in remaining)
        present = sum(prod(w[i] for i in e) for e in remaining if e not in ell)
        value = b*b*(factorial(r)*present/b**r - clique(n-a, r))/c
        err_b = b*b*(factorial(r)*unbroken/b**r - clique(b, r))/c - (total-ma)
        pairs = sum(d[i] for i in selected)-cover
        assert 0 <= pairs <= overlap
        normal = ((n/b)**(r-2)-1)*(sum(ell.values())-cover)
        normal -= (r-2)*s*sum(ell.values())/n
        template = b*b*(clique(b, r)-clique(n-a, r))/c - t
        # Retain every error term in the expansion leading to (12).
        actual = (sum(1-w[i]**2 for i in selected) + (1-2*s/n)*gain
                  - (r-2)*s*err/n + err_b - err
                  + sum(local_errors[i] for i in selected)
                  - pairs - normal + template)
        assert actual == value
    assert first >= 2*a*total/(n+total)
    return len(law)


def clipped():
    tested = 0
    for denom in [4, 7, 10]:
        for top in range(1, 4*denom+1):
            w = [F(top, denom)] + [F(1, denom)]*(24*denom - top)
            v = [max(0, h*(2-h)) for h in w]
            m = sum(h*(1-h) for h in w)
            assert 0 < m and 24 + m <= sum(v) <= 48
            assert max(v) <= 1
            assert sum(a*(1-h*h) for a, h in zip(v, w)) >= 2*m
            tested += 1
    return tested


if __name__ == "__main__":
    print("Truncated sampling identities", clipped())
    print("Two-sided rounding laws and moment checks", check_rounding())
    print("Deterministic score examples", score_examples())
    splits = sum(exact_terms(r, n, n+extra, 2, eps)
                 for r, n in [(3, 5), (4, 6), (5, 7), (6, 8)]
                 for extra in (0, 1) for eps in (F(1, 3), F(1, 10**24)))
    print("Weighted support splits and cancellation identities", splits)
