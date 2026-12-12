"""Check all fourteen partial signed-row examples from ROWS.md using integers."""

from itertools import combinations
from pathlib import Path

I = range(99)
T = range(3)
W = range(3, 9)
G = range(9, 21)
base = range(21)


def check(record):
    header, *body = record.splitlines()
    h, n, *z = map(int, header.split())
    size = 39 + h + n
    assert len(z) == size
    core = range(size)
    masks = [int(word, 16) for line in body for word in line.split()]
    assert len(masks) == 99 and all(0 <= a < 2**99 for a in masks)
    adj = [{j for j in I if a >> j & 1} for a in masks]
    assert all(len(s) == 14 and i not in s for i, s in enumerate(adj))
    assert all((i in adj[j]) == (j in adj[i]) for i in base for j in I)
    assert all((i in adj[j]) == (j in adj[i]) for i, j in combinations(core, 2))
    assert all(len(adj[i] & adj[j] & set(core)) + (j in adj[i]) <= 2
               for i, j in combinations(core, 2))

    # Each row is compatible with all 21 fixed signed rows.
    sigma = [[2 * (j in s) + (i == j) - 1 for j in I] for i, s in enumerate(adj)]
    for i in base:
        for j in I:
            assert sum(a * b for a, b in zip(sigma[i], sigma[j])) == 49 * (1 + (i == j))

    assert all(adj[i] & set(T) == set(T) - {i} for i in T)
    assert adj[2] == {0, 1, *G}
    assert all(len(adj[i] & set(G)) == 1 for i in G)
    assert all(not adj[i] & set(T) for i in W)
    for i in W:
        assert adj[i] & set(W) == {j for j in W if (i < 6) != (j < 6) and i % 3 != j % 3}
    fa, fb = (adj[i] - set(T) for i in (0, 1))
    assert len(fa) == 12
    assert len(fb) == 12 and not fa & fb
    F = fa | fb
    assert F == set(range(size, size + 24))
    c = [len(s & {3, 4, 5}) for s in adj]
    r = [len(s & {6, 7, 8}) for s in adj]
    assert all(c[i] + r[i] == 1 for i in F)
    assert all((c[i] + r[i] > 0) == (i in core) for i in I[21:] if i not in F)
    assert sum(c[i] + r[i] == 0 for i in G) == h
    assert sum(c[i] + r[i] == 3 for i in G) == n

    u = [int(i in W) - (i in T) for i in I]
    w = [int(3 <= i < 6) - (6 <= i < 9) for i in I]
    f = [(c[i] - r[i]) * (i in F) for i in I]
    q = [c[i] + r[i] - (i in G) if i >= 9 and i not in F else 0 for i in I]
    d = [c[i] - r[i] if i >= 9 and i not in F else 0 for i in I]
    assert sum(t != 0 for t in d) == 18 + 3 * n
    assert sum(t * t for t in d) == 36
    assert [q.count(-1), q.count(1), q.count(2)] == [h, 3 * h, 18 - h]
    for i in I:
        if i >= 9 and i not in F:
            g = int(i in G)
            assert max(c[i], r[i]) <= 2
            assert c[i] != 2 or r[i] == g
            assert r[i] != 2 or c[i] == g
            assert len(adj[i] & fa) == len(adj[i] & fb) == 2 - g

        def dot(v, row=sigma[i]):
            return sum(a * b for a, b in zip(row, v))

        assert dot(u) == 5 * u[i] + 2 * q[i] - 3
        assert dot(q) == 12 * u[i] - 5 * q[i] - 24
        assert dot(w) == -3 * w[i] + 2 * f[i] + 2 * d[i]
        assert dot(d) == 6 * f[i] + 12 * w[i] - d[i]
        assert dot(f) == -3 * f[i] + 8 * w[i] + 4 * d[i]
    energy = sum(d[i] * sigma[i][j] * d[j] for i in core for j in core)
    assert energy == -36
    value = 27 * sum(t * t for t in z) + sum(z)**2
    value -= 9 * sum(z[i] * z[j] for i in core for j in adj[i] if j in core)
    assert value < 0
    print(h, n, size, energy, value)
    return h, n


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    records = Path(__file__).with_name("signed-cases.txt").read_text().strip().split("\n\n")
    print("h n order signed-energy quadratic-form")
    assert [check(row) for row in records] == [
        (h, n) for h in range(3, 8) for n in range(max(0, 2 * h - 12), h // 2 + 1)
    ]
