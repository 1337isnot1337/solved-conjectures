"""Finite checks for the rigidity of complements of bounded-degree graphs.

1. Dimension count: the bound of Proposition 10 is compared with c(rho) for all parameters with k <= KMAX.
2. Theorem 1: for sample graphs F the products b_i*b_j (ij in F) are independent. The computation is modulo a
   prime. Full rank modulo a prime implies full rank for generic real vectors, so each success is a proof
   for that graph. For small graphs the rank of the rigidity matrix of the complement is computed as well.
3. Proposition 10: Steps 2 to 5 of its proof hold at every matrix W, not only at generic ones. They are tested
   on sample matrices W of low rank.
All failures raise exceptions. Standard library only.
"""
import random
from fractions import Fraction

P = 2**31 - 1
KMAX = 24


def need(condition, *info):
    if not condition:
        raise RuntimeError(info)


def rank(rows):
    rows = [r[:] for r in rows]
    if not rows:
        return 0
    r = 0
    for c in range(len(rows[0])):
        pivot = next((i for i in range(r, len(rows)) if rows[i][c] % P), None)
        if pivot is None:
            continue
        rows[r], rows[pivot] = rows[pivot], rows[r]
        inverse = pow(rows[r][c], P - 2, P)
        top = rows[r] = [x * inverse % P for x in rows[r]]
        for i in range(r + 1, len(rows)):
            f = rows[i][c]
            if f:
                rows[i] = [(x - f * y) % P for x, y in zip(rows[i], top)]
        r += 1
        if r == len(rows):
            break
    return r


def nullspace(a, columns):
    """Basis of {v : a v = 0} modulo P."""
    a = [r[:] for r in a]
    pivots = []
    r = 0
    for c in range(columns):
        q = next((i for i in range(r, len(a)) if a[i][c] % P), None)
        if q is None:
            continue
        a[r], a[q] = a[q], a[r]
        inverse = pow(a[r][c], P - 2, P)
        a[r] = [x * inverse % P for x in a[r]]
        for i in range(len(a)):
            if i != r and a[i][c]:
                f = a[i][c]
                a[i] = [(x - f * y) % P for x, y in zip(a[i], a[r])]
        pivots.append(c)
        r += 1
        if r == len(a):
            break
    basis = []
    for free in range(columns):
        if free not in pivots:
            v = [0] * columns
            v[free] = 1
            for i, c in enumerate(pivots):
                v[c] = -a[i][free] % P
            basis.append(v)
    return basis


def codimension(rho, k):
    """c(rho) of Lemma 7, from the definition as a minimum over isotropic ranks j."""
    return min((rho - j) * (k - j) + j * (j + 1) // 2 for j in range(min(k, rho // 2) + 1))


def covered(k, n, d, edges=None):
    """The hypotheses of Theorem 1 for maximum degree at most d."""
    if edges is None:
        edges = n * d // 2
    if n < k + 2 or d < 1:
        return False
    return ((2 * d <= k and n * d <= k * (k + 1))
            or (4 * d <= k + 1 and 2 * edges <= k * (k + 1))
            or (2 * d == k + 1 and n <= 2 * k and (9 * n < 32 * d or d <= 4)))


def check_count():
    cases = 0
    open_cases = []
    for k in range(1, KMAX + 1):
        c = [0] + [codimension(rho, k) for rho in range(1, 2 * k + 4)]
        for rho in range(1, 2 * k + 1):
            need(8 * c[rho] == rho * (4 * k + 2 - rho) + (4 * k + 1 - 2 * rho if rho % 2 else 0), "(2.1)", k, rho)
        need(all(2 * x == k * (k + 1) for x in c[2 * k:]), "large rank", k)
        for d in range(1, (k + 1) // 2 + 1):
            for n in range(max(k + 2, d + 1), k * (k + 1) // d + 1):
                fails = [rho for rho in range(1, min(2 * k, n) + 1)
                         if d * rho * (2 * n - rho) // (2 * n) > c[rho]]
                cases += 1
                need(bool(fails) != covered(k, n, d), "count", k, n, d, fails)
                if fails:
                    open_cases.append((n, n - 1 - k, n - 1 - d, tuple(fails)))
    first = min(open_cases)
    need(first == (18, 8, 12, (6, 8, 10, 12)), "smallest open case", first)
    # Corollary 3 in the original variables n, d, delta.
    for n in range(3, 90):
        for d in range(1, n - 1):
            for delta in range(n - 1):
                if 2 * delta >= n + d - 2 and n * delta >= 2 * d * n - d * (d + 1):
                    stated = ((n + d) % 2 == 1 or 16 * d < 7 * n or 2 * d >= n - 1
                              or delta >= n - 5 or 2 * delta >= n + d - 1)
                    D = n - 1 - delta
                    k = n - 1 - d
                    proved = (2 * D <= k and n * D <= k * (k + 1)) or \
                             (2 * D == k + 1 and n <= 2 * k and (9 * n < 32 * D or D <= 4))
                    need(stated == proved, "Corollary 3", n, d, delta)
    return cases, len(open_cases)


def sample_graph(n, d, kind, rng):
    edges = set()
    degree = [0] * n

    def fill(vertices):
        pairs = [(i, j) for i in vertices for j in vertices if j < i]
        rng.shuffle(pairs)
        for i, j in pairs:
            if degree[i] < d and degree[j] < d and (i, j) not in edges:
                edges.add((i, j))
                degree[i] += 1
                degree[j] += 1

    if kind == "random":
        fill(range(n))
    elif kind == "bipartite blocks":
        start = 0
        while start + 2 * d <= n:
            for i in range(d):
                for j in range(d):
                    edges.add((start + d + j, start + i))
            for v in range(start, start + 2 * d):
                degree[v] = d
            start += 2 * d
        fill(range(start, n))
    elif kind == "cliques":
        for i in range(n):
            for j in range(i):
                if i // (d + 1) == j // (d + 1):
                    edges.add((i, j))
    elif kind == "circulant":
        for i in range(n):
            for s in range(1, d // 2 + 1):
                j = (i + s) % n
                if j != i:
                    edges.add((max(i, j), min(i, j)))
        if d % 2 and n % 2 == 0:
            for i in range(n // 2):
                edges.add((i + n // 2, i))
    degree = [0] * n
    for i, j in edges:
        degree[i] += 1
        degree[j] += 1
    return edges, max(degree, default=0)


def products_independent(n, k, edges, rng):
    b = [[rng.randrange(P) for _ in range(k)] for _ in range(n)]
    rows = [[(b[i][s] * b[j][t] + b[i][t] * b[j][s]) % P for s in range(k) for t in range(s + 1)] for i, j in edges]
    return rank(rows) == len(edges)


def complement_rigid(n, d, edges, rng):
    p = [[rng.randrange(P) for _ in range(d)] for _ in range(n)]
    rows = []
    for i in range(n):
        for j in range(i):
            if (i, j) not in edges:
                row = [0] * (d * n)
                for s in range(d):
                    row[d * i + s] = (p[i][s] - p[j][s]) % P
                    row[d * j + s] = (p[j][s] - p[i][s]) % P
                rows.append(row)
    return rank(rows) == d * n - d * (d + 1) // 2


def check_theorem(rng):
    count = direct = 0
    for k in range(1, 8):
        for d in range(1, (k + 1) // 2 + 1):
            top = k * (k + 1) // d
            for n in sorted({top, top - 1, (top + k + 2) // 2, min(top, 2 * k), min(top, 2 * k - 1), k + 2}):
                for kind in ("random", "bipartite blocks", "cliques", "circulant"):
                    if n <= d:
                        continue
                    edges, largest = sample_graph(n, d, kind, rng)
                    if largest > d or not covered(k, n, d, len(edges)):
                        continue
                    need(products_independent(n, k, edges, rng), "dependent", k, d, n, kind)
                    count += 1
                    if n <= 12:
                        need(complement_rigid(n, n - 1 - k, edges, rng), "flexible", k, d, n, kind)
                        direct += 1
    # The complement of K_{3,3} is disconnected. With k = 4 it meets the Maxwell count but not the degree condition.
    k33 = {(3 + j, i) for i in range(3) for j in range(3)}
    need(not products_independent(6, 4, k33, rng), "K33 products")
    need(not complement_rigid(6, 1, k33, rng), "K33 complement")
    return count, direct


class Span:
    def __init__(self):
        self.rows = {}

    def add(self, v):
        v = v[:]
        for c in range(len(v)):
            if v[c]:
                if c in self.rows:
                    f = v[c]
                    v = [(x - f * y) % P for x, y in zip(v, self.rows[c])]
                else:
                    inverse = pow(v[c], P - 2, P)
                    self.rows[c] = [x * inverse % P for x in v]
                    return


def tangent_bound(w, edges):
    """e(F) - dim P_F(C) for the pairs (S,V) and (S,S) over all S."""
    n = len(w)
    span = Span()

    def lift(vector, support):
        full = [0] * n
        for value, i in zip(vector, support):
            full[i] = value
        return full

    def add(x, y):
        span.add([(x[i] * y[j] + x[j] * y[i]) % P for i, j in edges])

    for mask in range(1, 1 << n):
        s = [i for i in range(n) if mask >> i & 1]
        left = [lift(v, s) for v in nullspace([[w[i][j] for i in s] for j in range(n)], len(s))]
        right = nullspace([w[i] for i in s], n)
        for x in left:
            for y in right:
                add(x, y)
        inner = [lift(v, s) for v in nullspace([[w[i][j] for j in s] for i in s], len(s))]
        for a, x in enumerate(inner):
            for y in inner[:a + 1]:
                add(x, y)
    return len(edges) - len(span.rows)


def check_proposition(rng, samples):
    tight = 0
    done = 0
    while done < samples:
        n = rng.randint(3, 6)
        m = rng.randint(1, 2)
        values = rng.choice([[0, 1], [0, 1, -1], [0, 0, 1, 2, -1]])
        a, x = [], []
        while len(a) < n:       # rows (a_i, x_i) with a_i.x_i = 0 give a matrix of rank at most 2m with zero diagonal
            u = [rng.choice(values) for _ in range(m)]
            v = [rng.choice(values) for _ in range(m)]
            if sum(s * t for s, t in zip(u, v)) == 0:
                for _ in range(min(rng.randint(1, 3), n - len(a))):
                    f = rng.randint(1, 50)
                    a.append([f * s for s in u])
                    x.append([f * s for s in v])
        w = [[sum(a[i][t] * x[j][t] + x[i][t] * a[j][t] for t in range(m)) % P if i != j else 0
              for j in range(n)] for i in range(n)]
        edges = [(i, j) for i in range(n) for j in range(i) if w[i][j]]
        if not edges:
            continue
        degree = [0] * n
        for i, j in edges:
            degree[i] += 1
            degree[j] += 1
        d = max(degree)
        rho = rank(w)
        bound = Fraction(d * rho * (2 * n - rho), 2 * n)
        value = tangent_bound(w, edges)
        need(value <= bound, "Proposition 10", w, value, bound)
        tight += value == bound
        done += 1
    # Equality for K_{2,2} and K_{3,3} and rank 2.
    for d in (2, 3):
        w = [[0] * (2 * d) for _ in range(2 * d)]
        u = [rng.randrange(1, P) for _ in range(2 * d)]
        for i in range(d):
            for j in range(d, 2 * d):
                w[i][j] = w[j][i] = u[i] * u[j] % P
        edges = [(j, i) for i in range(d) for j in range(d, 2 * d)]
        need(rank(w) == 2 and tangent_bound(w, edges) == 2 * d - 1 == Fraction(2 * d * (4 * d - 2), 4 * d), "equality", d)
    return tight


def main():
    rng = random.Random(20261227)
    cases, left = check_count()
    print(f"count: {cases} parameter triples with k <= {KMAX}, {left} of them outside Theorem 1")
    print("theorem: %d graphs independent, %d of them also checked with the rigidity matrix" % check_theorem(rng))
    samples = 400
    print(f"proposition: {samples} matrices, {check_proposition(rng, samples)} with equality")
    print("all checks passed")


if __name__ == "__main__":
    main()
