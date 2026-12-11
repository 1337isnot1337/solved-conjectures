"""Check the covers and two-step counts in the projective norm graph."""

from collections import Counter
from itertools import product
from operator import xor

from check_shifts import field


def extension(q):
    if q in (2, 4, 8):
        # Work directly in F_(q^2), finding its subfield by Frobenius.
        return xor, field(q * q, {2: 7, 4: 19, 8: 67}[q])

    # Prime q. Code x+y*t by x+qy, using a quadratic nonresidue for t^2.
    d = next(i for i in range(q) if pow(i, (q - 1) // 2, q) == q - 1)

    def add(x, y):
        return (x % q + y % q) % q + q * ((x // q + y // q) % q)

    def mul(x, y):
        b, a = divmod(x, q)
        h, g = divmod(y, q)
        return (a * g + d * b * h) % q + q * ((b * g + a * h) % q)

    return add, [[mul(x, y) for y in range(q * q)] for x in range(q * q)]


def check(q):
    add, m = extension(q)
    E = range(q * q)
    assert all(set(row) == set(E) for row in m[1:])

    def frob(x):
        w = 1
        for _ in range(q):
            w = m[w][x]
        return w

    bar = list(map(frob, E))
    trace = [add(x, bar[x]) for x in E]
    norm = [m[x][bar[x]] for x in E]
    K = [x for x in E if x == bar[x]]
    assert len(K) == q and set(trace) == set(norm) == set(K)
    units = K[1:]
    pts = list(product(E, units))
    index = {p: i for i, p in enumerate(pts)}
    rows = []
    for x, a in pts:
        rows.append(
            sum(1 << j for j, (y, b) in enumerate(pts) if norm[add(x, y)] == m[a][b])
        )
    for i, (x, a) in enumerate(pts):
        for j, (y, b) in enumerate(pts):
            expected = (q * q - 1 if i == j else 0) if x == y else q + (a != b)
            assert (rows[i] & rows[j]).bit_count() == expected

    def matching(C):
        mask = sum(1 << index[p] for p in C)
        for p in C:
            i = index[p]
            assert (rows[i] & mask & ~(1 << i)).bit_count() <= 1

    cover = []
    for c in E:
        if norm[c] == 1:
            cover.append([(x, a) for x, a in pts if a == trace[m[c][x]]])
    for s in units:
        inv = m[s].index(1)
        cover.append([(x, a) for x, a in pts if a == add(m[s][norm[x]], inv)])
    cover.append([(x, a) for x, a in pts if x == 0])
    assert len(cover) == 2 * q + 1
    for C in cover:
        matching(C)
    assert Counter(p for C in cover for p in C) == {p: 2 for p in pts}
    if q % 2 == 0:
        for z in K:
            matching([(x, a) for x, a in pts if add(trace[x], a) == z])
        chosen = [index[x, trace[x]] for x in E if x < bar[x]]
        assert len(chosen) == q * (q - 1) // 2
        assert all(not (rows[i] >> j) & 1 for i, j in product(chosen, repeat=2))
    return len(pts), len(cover), len(pts) ** 2


if __name__ == "__main__":
    for q in (2, 3, 4, 5, 7, 8):
        print(q, *check(q))
