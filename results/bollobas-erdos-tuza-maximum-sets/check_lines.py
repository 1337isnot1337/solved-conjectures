"""Finite checks for lines.md. Run with Python 3 and the standard library."""

from itertools import combinations, product
from math import comb, log
from random import Random


def geometry(q):
    """Check the symplectic quadrangle over a small prime field."""
    def normalize(x):
        a = pow(next(i for i in x if i), -1, q)
        return tuple(a * i % q for i in x)

    def orthogonal(x, y):
        return (x[0]*y[1] - x[1]*y[0] + x[2]*y[3] - x[3]*y[2]) % q == 0

    points = sorted({normalize(x) for x in product(range(q), repeat=4) if any(x)})
    t = (q + 1) * (q*q + 1)
    assert len(points) == t
    number = {x: i for i, x in enumerate(points)}
    orth = [{j for j, y in enumerate(points) if orthogonal(x, y)} for x in points]
    lines = set()
    for i, j in combinations(range(t), 2):
        if j in orth[i]:
            x, y = points[i], points[j]
            line = {number[normalize(tuple((a + u*b) % q for a, b in zip(x, y)))]
                    for u in range(q)}
            lines.add(frozenset(line | {j}))
    lines = sorted(lines, key=sorted)
    assert len(lines) == t and all(len(e) == q+1 for e in lines)
    stars = [{j for j, e in enumerate(lines) if i in e} for i in range(t)]
    for i, star in enumerate(stars):
        assert len(star) == q + 1
        for e in lines:
            assert len(e & orth[i]) == (q+1 if i in e else 1)
        for j in range(t):
            # Entries of MM^T and D^2, respectively.
            assert len(star & stars[j]) == q*(i == j) + (j in orth[i])
            assert len(orth[i] & orth[j]) == q*q*(i == j) + q+1
    assert all(len(e & f) <= 1 for e, f in combinations(lines, 2))
    print(f"q={q}: {t} points and lines, incidence and moment identities passed")
    return lines, stars


def independent(vertices, edges):
    return all(y not in edges[x] for x, y in combinations(vertices, 2))


def lifting():
    lines, stars = geometry(2)
    t = len(lines)
    # A 7-cycle colored in three parts, the final singleton padded to size 3.
    colors = [(0, 2, 4), (1, 3, 5), (6, 7, 8)]
    F = [{(i+1) % 7, (i-1) % 7} for i in range(7)] + [set(), set()]
    for z, x in product((7, 8), range(6)):
        F[z].add(x)
        F[x].add(z)
    assert all(independent(c, F) for c in colors)
    best = [set(w) for w in combinations(range(9), 3) if independent(w, F)]
    assert not any(independent(w, F) for w in combinations(range(9), 4))
    assert all(any(b.isdisjoint(w) for b in best)
               for w in combinations(range(9), 2))
    assert any(all(b.intersection(w) for b in best)
               for w in combinations(range(9), 3))

    rng = Random(1751)
    maps = []
    for star in stars:
        f = {}
        for j in sorted(star):
            for a, x in enumerate(rng.sample(rng.choice(colors), 3)):
                f[3*j + a] = x
        maps.append(f)
    V = range(3*t)
    G = [set() for _ in V]
    for x, y in combinations(V, 2):
        i, j = x//3, y//3
        if i == j:
            continue
        meet = lines[i] & lines[j]
        if meet:
            f = maps[next(iter(meet))]
            if f[x] != f[y] and f[y] not in F[f[x]]:
                continue
        G[x].add(y)
        G[y].add(x)

    # Check all candidate optima globally, then all deletions locally.
    sets = [w for w in combinations(V, 3) if independent(w, G)]
    assert len(sets) >= t
    assert not any(independent(w, G) for w in combinations(V, 4))
    assert all(any(all(x in f for x in w) for f in maps) for w in sets)
    cases = 0
    for f in maps:
        valid = [set(w) for w in combinations(f, 3) if independent(w, G)]
        for j in range(10):
            for subset in combinations(f, j):
                W = set(subset)
                image = {f[x] for x in W}
                assert any(w <= W for w in valid) == any(b <= image for b in best)
                cases += 1
    print(f"Lift on {len(G)} vertices: alpha=3, {len(sets)} optima, {cases} local subsets")


def probability_checks():
    tests = 0
    for s in range(1, 33):
        for a, u in product(range(s+1), repeat=2):
            # Choose a surviving positions. Avoid u specified images.
            assert comb(s-u, a) * s**u <= comb(s, a) * (s-a)**u
            tests += 1
    # Logarithmic costs per geometric point in the two union bounds.
    for s, r in product((2, 3, 13, 257, 10**12), (1, 2, 3, 101, 10**6)):
        T = 10**4 * r*r * log(2*r*s)
        assert 8/T < 1/8
        assert log(s+1) + log(2) + (log(r)-T/(16*r))/4 < 0
        assert 1 + 2*log(r) < T/(8*r)
        assert log(2) - T/(16*r*r) < 0
    print(f"Sampling inequality: {tests} exact cases, probability budgets passed")


if __name__ == "__main__":
    lifting()
    for prime in (3, 5):
        geometry(prime)
    probability_checks()
