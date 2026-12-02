from functools import lru_cache
from math import factorial, prod, sin, pi
from itertools import product


def partitions(n, cap):
    if n == 0:
        yield ()
    for a in range(min(cap, n), 0, -1):
        for tail in partitions(n - a, a):
            yield (a,) + tail


@lru_cache(None)
def character(lam, cyc):
    if not cyc:
        return int(not lam)
    k = cyc[0]
    beta = tuple(v + len(lam) - 1 - i for i, v in enumerate(lam))
    beads = set(beta)
    ans = 0
    for b in beta:
        u = b - k
        if u < 0 or u in beads:
            continue
        nxt = sorted((beads - {b}) | {u}, reverse=True)
        shape = tuple(w for i, x in enumerate(nxt) if (w := x - len(lam) + 1 + i) > 0)
        ans += (-1) ** sum(u < x < b for x in beta) * character(shape, cyc[1:])
    return ans


def dim(lam):
    return factorial(sum(lam)) // prod(
        v - j + sum(w > j for w in lam[i + 1 :])
        for i, v in enumerate(lam)
        for j in range(v)
    )


def conjugate(lam):
    return tuple(sum(v > j for v in lam) for j in range(lam[0]))


def check(n):
    m = n * (n - 1)
    classes = []
    for f, t, two in product(range(4), range(2), range(2)):
        s = n - f - 2 * t
        cyc = ((s - 3, 3) if two else (s,)) + (2,) * t + (1,) * f
        classes.append((f, t, tuple(sorted(cyc, reverse=True))))
    low = [(n,), (n - 1, 1), (n - 2, 2), (n - 2, 1, 1)]
    skipped = set(low + [conjugate(x) for x in low])
    for f, t, cyc in classes:
        values = [1, f - 1, f * (f - 1) // 2 + t - f, (f - 1) * (f - 2) // 2 - t]
        for lam, w in zip(low, values):
            assert character(lam, cyc) == w
            assert character(conjugate(lam), cyc) == (-1) ** (n - len(cyc)) * w
    tested = failed = 0
    for lam in partitions(n, n):
        if lam in skipped:
            continue
        degree = dim(lam)
        vals = [abs(character(lam, cyc)) for f, t, cyc in classes]
        tested += 1
        failed += degree <= m * max(vals)
    if n % 2:
        A = [0] * ((n - 1) // 2) + [1] + [2] * ((n - 1) // 2)
        B = [0] * ((n - 1) // 2) + [1, 1] + [2] * ((n - 5) // 2) + [3]
        groups = [A, B] * ((n - 1) // 2)
    else:
        groups = [[0] * (n // 2) + [2] * (n // 2)] * (n - 1)
    fs = sum(groups, [])
    ts = [1] * (m // 2) + [0] * (m // 2)
    assert all(len(g) == sum(g) == n for g in groups)
    assert sum(x * (x - 1) for x in fs) == m
    for v in [
        [x * (x - 1) // 2 + t - x for x, t in zip(fs, ts)],
        [(x - 1) * (x - 2) // 2 - t for x, t in zip(fs, ts)],
    ]:
        assert sum(v) == 0 and max(map(abs, v)) <= 1
        d = n * (n - 3) // 2
        assert sum(x * x for x in v) < d * (d - 1 / sin(pi / m) - 2)
    return tested, failed


for n in (20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30):
    t, f = check(n)
    print(n, t, f, flush=True)
    character.cache_clear()
