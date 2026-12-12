"""Finite checks for TWISTS.md and ANDRE.md. Python 3.12, standard library."""

from collections import Counter
from itertools import product
from math import gcd


class Field:
    """Polynomial coordinates, with powers of a primitive element found by search."""

    def __init__(self, p, n):
        self.p, self.n = p, n
        self.q = q = p**n
        self.digits = [[a // p**i % p for i in range(n)] for a in range(q)]
        self.sub = [[self.pack([(u - v) % p for u, v in zip(x, y)])
                     for y in self.digits] for x in self.digits]
        # Try all reductions X^n = w, stopping if the orbit of 1 exhausts
        # the nonzero residue classes. Then every nonzero element is a unit.
        for w in self.digits[1:]:
            orbit = []
            x = 1
            for _ in range(q - 1):
                orbit.append(x)
                y = self.digits[x]
                x = self.pack([(a + y[-1] * b) % p
                               for a, b in zip([0] + y[:-1], w)])
                if x == 1:
                    break
            if x == 1 and len(set(orbit)) == q - 1 and 0 not in orbit:
                self.exp = orbit
                break
        else:
            raise AssertionError("no primitive polynomial")
        self.log = {x: i for i, x in enumerate(self.exp)}

    def pack(self, v):
        return sum(a * self.p**i for i, a in enumerate(v))

    def mul(self, x, y):
        if not x or not y:
            return 0
        return self.exp[(self.log[x] + self.log[y]) % (self.q - 1)]

    def power(self, x, u):
        return self.exp[self.log[x] * u % (self.q - 1)] if x else 0

    def span_reps(self, d, dim):
        # A polynomial basis of the degree-d subfield over the prime field.
        assert self.n % d == 0 and dim <= d
        basis = [self.exp[i * ((self.q - 1) // (self.p**d - 1))]
                 for i in range(dim)]
        reps = set()
        for digits in product(range(self.p), repeat=dim):
            if next((u for u in digits if u), 0) != 1:
                continue
            x = 0
            for a, v in zip(digits, basis):
                x = self.sub[x][self.mul((-a) % self.p, v)]
            reps.add(x)
        assert 0 not in reps and len(reps) == (self.p**dim - 1) // (self.p - 1)
        return reps


def graphs_and_directions(field, d):
    p, n, q = field.p, field.n, field.q
    frob = [[field.power(x, p**k) for x in range(q)] for k in range(n)]
    maps = [[[field.mul(c, x) for x in row] for c in range(q)] for row in frob]
    # Explicit roots, independent of the gcd formula and subfield norms.
    roots = {(k, t): [sum(x == y for x, y in zip(frob[k], row))
                       for row in maps[t]]
             for k in range(n) for t in range(0, n, d)}
    return maps, roots


def check_lines(field, slopes, graphs, cap):
    q = field.q
    # Equality of two slopes at a nonzero input would violate the spread axiom.
    assert all(len({row[i] for row in slopes}) == q for i in range(1, q))
    points = {(x, y) for graph in graphs for x, y in enumerate(graph)}
    # Add just the vertical point at infinity.
    vertical = Counter(x for x, _ in points)
    sizes = [1] + [1 + vertical[x] for x in range(q)]
    for row in slopes:
        counts = [0] * q
        for x, y in points:
            counts[field.sub[y][row[x]]] += 1
        sizes.extend(counts)
    assert len(sizes) == q*q + q + 1
    assert min(sizes) == 1 and max(sizes) <= cap
    return len(sizes), max(sizes)


def check_family(p, n, d):
    f = Field(p, n)
    q = f.q
    maps, roots = graphs_and_directions(f, d)
    e = f.exp
    mod = p**d - 1
    ratios = [[e[(i - z) % (q - 1)] for i in range(q - 1)] for z in range(q - 1)]
    outcomes = Counter()
    checked = lines = 0
    largest = 0
    for t in product(range(0, n, d), repeat=mod):
        # N_d(alpha^i) has index i modulo p^d-1 in the base field.
        twists = [t[i % mod] for i in range(q - 1)]
        slopes = [maps[0][0]] + [maps[j][a] for a, j in zip(e, twists)]
        best = (n + 1, None, None)
        for k in range(n):
            m = p**gcd(k, d) - 1
            fibres = [max(gcd(n, k - j) for j in t[u::m]) for u in range(m)]
            for i, c in enumerate(e):
                s = fibres[i % m]
                peak = max(roots[k, j][r] for j, r in zip(twists, ratios[i]))
                assert peak == p**s, (p, n, d, t, k, c, peak, s)
                checked += 1
                if s < best[0]:
                    best = (s, k, c)
        s, k, c = best
        assert s < n
        # All test families have prime d and prime h. In characteristic two
        # the fibre for b=1 is the entire base multiplicative group.
        h = n // d
        if d == h:
            assert s == 1
        elif p == 2:
            assert s == (min(d, h) if len(set(t)) == h else 1)
        outcomes[s] += 1
        big = d > s
        reps = f.span_reps(d if big else n, s + 1)
        scalars = {f.mul(c, f.power(a, p**k - p**j))
                   for a in reps for j in ({0} if big else set(t))}
        assert all(f.power(x, (q - 1) // (p**gcd(k, d) - 1)) ==
                   f.power(c, (q - 1) // (p**gcd(k, d) - 1)) for x in scalars)
        # The extra point at infinity lies only on the vertical affine
        # lines, which have at most one affine point per graph.
        cap = len(scalars) * p**s
        if p == 2 and d != h and len(set(t)) < h:
            assert cap <= 6
        count, peak = check_lines(f, slopes, [maps[k][x] for x in scalars], cap)
        lines += count
        largest = max(largest, peak)
    print(f"p={p} n={n} d={d} gamma={dict(outcomes)} graphs={checked} "
          f"lines={lines} maximum={largest}", flush=True)
    return sum(outcomes.values()), checked, lines


def matrix_case():
    # Order 64, regarded as a plane on pairs of vectors in F_8^2.
    # Assign prime Frobenius twists 0 and 2 by the norm down to F_4.
    # Both act semilinearly over F_8, with 2 nontrivial there.
    f = Field(2, 6)
    f8 = [0] + f.exp[::9]
    alpha = f.exp[1]
    coords = {x ^ f.mul(alpha, y): (x, y) for x in f8 for y in f8}
    assert len(coords) == 64
    # The graph uses coordinatewise squaring in this F_8-basis.
    graph = [f.power(x, 2) ^ f.mul(alpha, f.power(y, 2))
             for x, y in map(coords.get, range(64))]
    slopes = [[0] * 64]
    for i, a in enumerate(f.exp):
        t = 2 if i % 3 else 0
        row = [f.mul(a, f.power(x, 2**t)) for x in range(64)]
        assert all(row[f.mul(lam, x)] == f.mul(f.power(lam, 2**t), row[x])
                   for x in range(64) for lam in f8)
        slopes.append(row)
    # Both dilations give the same family, so count its lines only once.
    coeff = set(f8) - {0}
    for t in (0, 2):
        assert {f.power(lam, 2 - 2**t) for lam in coeff} == coeff
    graphs = [[f.mul(a, x) for x in graph] for a in coeff]
    for g in graphs:
        assert max(sum(x == y for x, y in zip(g, row)) for row in slopes) <= 4
    count, peak = check_lines(f, slopes, graphs, 4 * len(coeff))
    print(f"matrix t=0,2 graphs={len(coeff)} lines={count} maximum={peak}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    totals = [check_family(*params) for params in
              [(2, 4, 2), (2, 6, 2), (2, 6, 3), (3, 4, 2)]]
    counts = tuple(map(sum, zip(*totals)))
    assert counts == (419, 140990, 2347747)
    print("Totals (assignments, graphs, projective lines)", counts)
    matrix_case()
