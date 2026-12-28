"""Finite checks for the rigidity of random graphs. Standard library only. Failures raise exceptions.

All ranks are computed modulo a prime for random vectors. A rank modulo a prime is a lower bound for the generic
rank, so "rigid" and "independent" are proved for the sampled graphs. The theorem itself is asymptotic and is not
tested by these samples.
"""
import random

P = 2**31 - 1


def need(condition, *info):
    if not condition:
        raise RuntimeError(info)


class Span:
    """Row space modulo P. add returns True if the rank increases."""

    def __init__(self):
        self.rows = {}

    def reduce(self, v):
        v = v[:]
        for c in range(len(v)):
            if v[c] and c in self.rows:
                f = v[c]
                row = self.rows[c]
                for i in range(c, len(v)):
                    v[i] = (v[i] - f * row[i]) % P
        return v

    def add(self, v):
        v = self.reduce(v)
        c = next((i for i, x in enumerate(v) if x), None)
        if c is None:
            return False
        inverse = pow(v[c], P - 2, P)
        self.rows[c] = [x * inverse % P for x in v]
        return True


def vectors(count, dimension, rng):
    return [[rng.randrange(P) for _ in range(dimension)] for _ in range(count)]


def rigidity_rank(n, d, edges, rng):
    p = vectors(n, d, rng)
    span = Span()
    for i, j in edges:
        row = [0] * (d * n)
        for s in range(d):
            row[d * i + s] = (p[i][s] - p[j][s]) % P
            row[d * j + s] = (p[j][s] - p[i][s]) % P
        span.add(row)
    return len(span.rows)


def symmetric_rank(n, k, edges, rng):
    b = vectors(n, k, rng)
    span = Span()
    for i, j in edges:
        span.add([(b[i][s] * b[j][t] + b[i][t] * b[j][s]) % P for s in range(k) for t in range(s + 1)])
    return len(span.rows)


def tensor_rank(rows, columns, k, cells, rng):
    a, b = vectors(rows, k, rng), vectors(columns, k, rng)
    span = Span()
    for i, j in cells:
        span.add([x * y % P for x in a[i] for y in b[j]])
    return len(span.rows)


def pairs(n):
    return [(i, j) for i in range(n) for j in range(i)]


def full(n, d):
    return d * n - d * (d + 1) // 2


def check_identity(rng):
    """Identity (4.1): r(K_n) - r(G) = |F| - s(F) for the complement F of G."""
    count = 0
    for n in range(6, 13):
        for d in range(1, n - 1):
            q = rng.random()
            f = [e for e in pairs(n) if rng.random() < q]
            inside = set(f)
            g = [e for e in pairs(n) if e not in inside]
            left = full(n, d) - rigidity_rank(n, d, g, rng)
            right = len(f) - symmetric_rank(n, n - 1 - d, f, rng)
            need(left == right, "(4.1)", n, d, left, right)
            count += 1
    return count


def check_blocks(rng):
    """Lemma 6: the rank is at least the sum of the ranks of the blocks."""
    count = 0
    for m, size, k in ((2, 4, 2), (2, 4, 3), (3, 3, 2), (2, 5, 3), (3, 4, 3)):
        n = m * size
        for q in (0.3, 0.6, 0.9):
            cells = [(i, j) for i in range(n) for j in range(n) if rng.random() < q]
            total = tensor_rank(n, n, m * k, cells, rng)
            parts = 0
            for x in range(m):
                for y in range(m):
                    block = [(i - x * size, j - y * size) for i, j in cells if i // size == x and j // size == y]
                    parts += tensor_rank(size, size, k, block, rng)
            need(parts <= total <= min(len(cells), (m * k) ** 2), "Lemma 6", m, size, k, q, parts, total)
            count += 1
    return count


def check_patterns(rng):
    """Proposition 7 for M = 16: measured rank density against min(q, kappa^2)."""
    size, out = 16, []
    for k in (8, 12):
        for q in (0.2, 0.4, 0.7):
            cells = [(i, j) for i in range(size) for j in range(size) if rng.random() < q]
            rank = tensor_rank(size, size, k, cells, rng)
            top = min(len(cells), k * k)
            need(rank <= top, "rank bound", k, q)
            need(rank >= 0.85 * top, "rank density", k, q, rank, top)
            out.append(f"{rank}/{top}")
    return out


def check_random_graphs(rng):
    """Sample graphs G(n,p): rigid in dimension 0.8 of the largest one that the edge count allows."""
    out = []
    for n, p in ((22, 0.5), (26, 0.5), (30, 0.5), (24, 0.7), (24, 0.85), (28, 0.35)):
        g = [e for e in pairs(n) if rng.random() < p]
        top = max(d for d in range(1, n) if full(n, d) <= len(g))
        d = max(1, 4 * top // 5)
        need(rigidity_rank(n, d, g, rng) == full(n, d), "not rigid", n, p, d)
        need(rigidity_rank(n, top + 1, g, rng) < full(n, top + 1), "edge count", n, p, top)
        out.append(f"n={n} p={p}: d={d} of {top}")
    return out


def main():
    rng = random.Random(1227)
    print("identity (4.1):", check_identity(rng), "graphs")
    print("block inequality:", check_blocks(rng), "patterns")
    print("random patterns, rank over min(size, k^2):", ", ".join(check_patterns(rng)))
    for line in check_random_graphs(rng):
        print("rigid,", line)
    print("all checks passed")


if __name__ == "__main__":
    main()
