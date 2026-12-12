"""Finite checks for WALSH.md. Run with python3 and assertions enabled."""

from itertools import product
from random import Random


def sign(i, j):
    return (-1) ** ((i & j).bit_count() % 2)


def transform(values):
    """Unnormalized Walsh transform."""
    return [sum(a * sign(i, j) for j, a in enumerate(values))
            for i in range(len(values))]


def check_edges():
    # All coordinate matchings on two slots in three directions.
    total = 0
    for toggles in product(range(2), repeat=3):
        edges = [sum(1 << (z ^ (1 << i) ^ (t << 3))
                     for i, t in enumerate(toggles)) for z in range(16)]
        counts = [0] * 65536
        for mask in range(1, 65536):
            z = mask.bit_length() - 1
            counts[mask] = (counts[mask ^ (1 << z)]
                            + 2 * (edges[z] & mask).bit_count())
            n = mask.bit_count()
            assert 2 ** counts[mask] <= n ** n
        total += len(counts)
    return total


def check_family(fs, q, tests, affine=False):
    """Compare direct counts with both character expansions over binary groups."""
    h, m, d = len(fs), len(fs[0]), len(tests)
    assert h == 1 << d
    direct = [sum(sign(s, 1 << i)
                  * sum((f[v] ^ f[u ^ v]) == w for v in range(m))
                  for s, f in enumerate(fs))
              for i, (u, w) in enumerate(tests)]
    table = [0] * d
    graph = [0] * d
    for c in range(q):
        a = [transform([sign(c, f[v]) for f in fs]) for v in range(m)]
        assert all(sum(z*z for z in row) == h*h for row in a)
        if affine:
            assert all(sum(map(abs, row)) == h for row in a)
        for i, (u, w) in enumerate(tests):
            table[i] += sign(c, w) * sum(
                a[v][j] * a[u ^ v][j ^ (1 << i)]
                for v in range(m) for j in range(h))
        for r in range(m):
            b = [sum(sign(r, v) * a[v][j] for v in range(m)) for j in range(h)]
            for i, (u, w) in enumerate(tests):
                graph[i] += sign(r, u) * sign(c, w) * sum(
                    b[j]*b[j ^ (1 << i)] for j in range(h))
    assert table == [x * q * h for x in direct]
    assert graph == [x * m * q * h for x in direct]


def check_sharp(b, k):
    m = 2*b << k
    tests = [(1 << k | 1 << i, 2*j) for j in range(b) for i in range(k)]
    fs = []
    for s in range(1 << (b*k)):
        f = [(2*c*j) | (((s >> (k*j)) & z).bit_count() % 2)
             for j in range(b) for c in range(2) for z in range(1 << k)]
        for i, (u, w) in enumerate(tests):
            count = sum((f[v] ^ f[u ^ v]) == w for v in range(m))
            assert count == (0 if s & (1 << i) else m // b)
        fs.append(f)
    if b*k <= 6:
        check_family(fs, 2*b, tests, affine=True)
    return len(fs)


if __name__ == "__main__":
    assert __debug__
    print("induced subgraphs", check_edges())
    cases = [(1, 2), (2, 1), (2, 2), (2, 3), (4, 2)]
    print("sharpness patterns", sum(check_sharp(*z) for z in cases))
    rng = Random(1376)
    for _ in range(120):
        d = rng.randrange(1, 6)
        m, q = 4, 4
        fs = [[rng.randrange(q) for _ in range(m)] for _ in range(1 << d)]
        check_family(fs, q, rng.sample(list(product(range(m), range(q))), d))
    print("other table families", 120)
