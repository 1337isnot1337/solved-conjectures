"""Small exact checks for the marked switches in Sections 2–5. Python 3.12."""

from fractions import Fraction as F
from functools import cache
from itertools import permutations

# Two extra vertices. The original digraph has two arcs out of every vertex.
# These are tests of the counting identities, independent of the girth estimates.
n, N, T = 4, 6, 4
V = tuple(range(N))
z = F(T - 1, T)
B = [[F(1, N) if max(i, j) >= n else F(n, 2 * N) * ((j - i) % n in (1, 2))
      for j in V] for i in V]


def product(it):
    value = F(1)
    for x in it:
        value *= x
    return value


def multiply(a, b):
    return [[sum(a[i][k] * b[k][j] for k in V) for j in V] for i in V]


def cycles(p):
    seen = set()
    for x in V:
        if x in seen:
            continue
        u, c = x, []
        while u not in seen:
            seen.add(u)
            c.append(u)
            u = p[u]
        yield tuple(c)


def test(pi):
    P = [[B[u][pi[v]] for v in V] for u in V]
    Q = [[P[u][v] if max(u, pi[v]) < n else 0 for v in V] for u in V]
    power, plain = P, Q
    for t in range(1, 2 * T + 1):
        for u in V:
            for v in V:
                mass = power[u][v] - plain[u][v]
                assert 0 <= mass <= F(2, N)
                if (1 - F(N - n, N)) ** t * N <= F(1, 2):
                    assert mass >= F(1, 2 * N)
        power, plain = multiply(power, P), multiply(plain, Q)

    @cache
    def det(rows, cols):
        if not rows:
            return F(1)
        i = rows[0]
        return sum((-1) ** j * ((i == v) - z * P[i][v])
                   * det(rows[1:], cols[:j] + cols[j+1:]) for j, v in enumerate(cols))

    @cache
    def ratio(removed):
        keep = tuple(v for v in V if v not in removed)
        return det(keep, keep) / det(V, V)

    def green(y, x):
        return (-1) ** (x + y) * det(V[:x] + V[x+1:], V[:y] + V[y+1:]) / det(V, V)

    def switch(tau, moved):
        return ratio(frozenset(moved)) * product(z * P[i][tau[i]] for i in moved)

    assert det(V, V) > 0
    weight = det(V, V) * product(B[i][pi[i]] for i in V)
    first, marked, actions = {}, {}, {}
    for alt in supported:
        tau = tuple(pi.index(alt[i]) for i in V)
        nontrivial = [c for c in cycles(tau) if len(c) > 1]
        moved = [v for c in nontrivial for v in c]
        mass = switch(tau, moved)
        assert mass <= product(switch(tau, c) for c in nontrivial)
        actions[alt] = weight * mass
        if len(nontrivial) == 1:
            c = nontrivial[0]
            for x in c:
                edge = x, tau[x]
                first[edge] = first.get(edge, 0) + mass
                if any(max(v, pi[v]) >= n for v in c):
                    marked[edge] = marked.get(edge, 0) + mass
    for x in V:
        first[x, x] = switch(V, (x,))
        for y in V:
            assert first.get((x, y), 0) == z * P[x][y] * green(y, x)
            if max(x, pi[y]) < n:
                assert marked.get((x, y), 0) <= F(2 * T, N) * P[x][y]
    return actions


supported = [p for p in permutations(V) if all(B[i][p[i]] for i in V)]
actions = {p: test(p) for p in supported}
for p in supported:
    for q in supported:
        assert actions[p][q] == actions[q][p]
print(f"{len(supported)} permutations, {len(supported)**2} ordered switch comparisons passed")
