"""Exact small-host checks for the weighted clique and path estimates."""
from fractions import Fraction as F
from itertools import combinations, product
from math import factorial


def profiles():
    # Clique counts use a single denominator N^i, including in subhosts.
    # For these small hosts enumerate the neutralized images explicitly.
    n = 5
    V = set(range(n))
    pairs = list(combinations(V, 2))
    cases = drops = strict = zeros = 0
    powers = set()
    for mask in range(1 << len(pairs)):
        adj = [set() for _ in V]
        for i, (u, v) in enumerate(pairs):
            if mask & (1 << i):
                adj[u].add(v)
                adj[v].add(u)
        faces = [[] for _ in range(n + 1)]
        for j in range(n + 1):
            faces[j] = [frozenset(c) for c in combinations(V, j)
                        if all(v in adj[u] for u, v in combinations(c, 2))]

        def common(c):
            return V.intersection(*(adj[u] for u in c))

        def density(j, U):
            return F(factorial(j) * sum(c <= U for c in faces[j]), n**j)

        p = [density(i, V) for i in range(n + 1)]
        for q in range(2, n + 1):
            if not p[q]:
                continue
            m = q
            for i in range(q + 1, n + 1):
                if p[i]**(m-q+1) > p[m]**(i-q+1):
                    m = i
            b = m - q + 1
            powers.add(b)
            for k in range(1, m):
                j = m - k
                assert p[j]**b * p[m]**max(k-b, 0) <= p[m]**max(b-k, 0)
                weight = {}
                for W in faces[j]:
                    a = density(k, common(W))
                    if (2**k * a)**b >= p[m]**k:
                        weight[W] = a
                z = sum(weight.values(), F()) * F(factorial(j), n**j)
                assert p[m] >= z >= (1 - F(1, 2**k)) * p[m]
                drops += len(weight) < len(faces[j])
                for r in range(3):
                    total = F()
                    for y in product(V, repeat=r):
                        U = common(y)
                        dj = density(j, U)
                        probability = sum((a for W, a in weight.items() if W <= U), F())
                        probability *= F(factorial(j), n**j) / z
                        if dj:
                            total += probability / dj
                        else:
                            assert not probability
                            zeros += 1
                    assert total * p[m] <= 2 * n**r
                    strict += total * p[m] < 2 * n**r
                    cases += 1
    return cases, drops, strict, zeros, sorted(powers)


def exponents():
    B, p = 16384, 4096
    count = 0
    for M, r, b in product([1, 256, 512, 10000], [0, 1, 2, 3, 257, 10**9],
                           [1, 2, 16, 2**16, 10**9]):
        bp = b + B * (M + r) - 8*M
        a = F(p, bp)
        assert 0 < a <= F(1, 2) and r*a/(1-a) <= 2
        assert r*a <= 1 and a * (b + 2048*r) <= p
        assert 1 + 4097*M*r*a <= 4100*M
        count += 1
    assert 1 + 8194 + 4100 + 6*(2*B)*p < 10**9
    return count


if __name__ == "__main__":
    print("cases, discards, strict, zero terms, b values:", *profiles())
    print("exponent cases:", exponents())
