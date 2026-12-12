"""Local obstructions to nonsurjective restrictions of Conway eigenlattices."""

from collections import Counter
from functools import cache
from itertools import combinations, product

R = range(12)


def partitions(total=6, maximum=6):
    if total == 0:
        yield ()
    for part in range(min(total, maximum), 0, -1):
        for rest in partitions(total - part, part):
            yield (part,) + rest


def mates(part):
    pi = tuple(i ^ 1 for i in R)
    tau = []
    for m in part:
        start = len(tau)
        tau.extend(
            start + (i + (-1 if i % 2 == 0 else 1)) % (2 * m) for i in range(2 * m)
        )
    return pi, tuple(tau)


def system(b, alpha, pi, tau):
    v = b[-1]
    w = tuple(alpha * b[i] + b[pi[i]] for i in R)
    return tuple(b[i] - w[tau[i]] - alpha * w[i] + alpha * v for i in R) + (
        sum(b[:12]) + (alpha - 1) * v,
    )


def solutions(p, alpha, pi, tau, previous=None):
    # Column operations, tracking lifts of image generators.
    f = lambda b: system(b, alpha, pi, tau)
    pivots = {}
    kernel = []

    def reduce_column(c, d):
        for i, (u, w) in pivots.items():
            t = c[i] % p
            if t:
                c = [(x - t * y) % p for x, y in zip(c, u)]
                d = [(x - t * y) % p for x, y in zip(d, w)]
        return c, d

    for j in range(13):
        b = [int(i == j) for i in range(13)]
        c, d = reduce_column([x % p for x in f(b)], b)
        i = next((i for i, x in enumerate(c) if x), None)
        if i is None:
            kernel.append(d)
        else:
            t = pow(c[i], -1, p)
            pivots[i] = ([x * t % p for x in c], [x * t % p for x in d])
    direction = (
        [
            tuple(sum(u * t for u, t in zip(vals, a)) % p for vals in zip(*kernel))
            for a in product(range(p), repeat=len(kernel))
        ]
        if kernel
        else [(0,) * 13]
    )
    if previous is None:
        previous = (1, [(0,) * 13])
    n, prefixes = previous
    for b in prefixes:
        c, d = reduce_column([(x // n) % p for x in f(b)], [0] * 13)
        if any(c):
            continue
        for a in direction:
            r = tuple(x + n * ((y - z) % p) for x, y, z in zip(b, a, d))
            assert all(x % (n * p) == 0 for x in f(r))
            if len({i % p for i in r[:12]}) > 1:
                yield r


def norm(n, b, alpha, pi, tau):
    z, v = b[:12], b[12]
    w = tuple((alpha * z[i] + z[pi[i]]) % n for i in R)
    u = [alpha * v, 0, -v] + [-i for i in w] + list(z)
    a = (
        [-v - sum(w), (alpha - 1) * v + sum(z), alpha * v]
        + [alpha * v - w[tau[i]] + z[i] for i in R]
        + [z[pi[i]] - w[i] for i in R]
    )
    assert all((x + alpha * y) % n == 0 for x, y in zip(a, u)) and sum(u) % n == 0
    sq = (2 * alpha - 1) * sum((x + alpha * y) * y for x, y in zip(a, u)) + 2 * sum(
        u
    ) ** 2
    return sq % (2 * n * n) == n * (14 + alpha) * sum(u) % (2 * n * n)


def bundle(n, b, alpha, pi):
    z, v = b[:12], b[12]
    w = tuple((alpha * z[i] + z[pi[i]]) % n for i in R)
    return n, z, tuple((x + v) % n for x in w), 2 * v % n


def compatible(data, pi, tau, deep=True):
    mod, x, y, shift = zip(*data)
    z = tuple(zip(*x))
    w = tuple(zip(*y))
    if sorted(z) != sorted(w):
        return False

    def sums(u, a, d):
        return sorted(
            tuple((r + s + t) % n for r, s, t, n in zip(u[i], u[j], d, mod))
            for i, j in combinations(R, 2)
            if a[i] != j
        )

    if sums(z, pi, shift) != sums(w, tau, [0] * len(mod)):
        return False
    if not deep:
        return True
    for u, v, g, h, d in [
        (z, w, pi, tau, shift),
        (w, z, tau, pi, tuple(-s for s in shift)),
    ]:
        pairs = tuple(
            (i, j, tuple((r + s + t) % n for r, s, t, n in zip(u[i], u[j], d, mod)))
            for i, j in combinations(R, 2)
            if g[i] != j
        )
        for i in R:
            avail = Counter(v + v)
            avail.subtract((v[i], v[g[i]], v[h[i]], u[i]))
            if min(avail.values()) < 0:
                return False
            needs = tuple(sorted(t for j, k, t in pairs if i == j or i == k))
            if not split(mod, tuple(sorted(avail.elements())), needs):
                return False
    return True


@cache
def split(mod, items, sums):
    if not sums:
        return not items
    for i, x in enumerate(items):
        if i and items[i - 1] == x:
            continue
        y = tuple((a - b) % n for a, b, n in zip(sums[0], x, mod))
        if y >= x and y in items[i + 1 :]:
            j = items.index(y, i + 1)
            if split(mod, items[:i] + items[i + 1 : j] + items[j + 1 :], sums[1:]):
                return True
    return False


def surviving(p, alpha, pi, tau):
    # Retain every scalar and every allowed translation of a character.
    def check(n, b):
        data = [bundle(n, b, alpha, pi)]
        return (
            compatible(data, pi, tau, False)
            and norm(n, b, alpha, pi, tau)
            and compatible(data, pi, tau)
        )

    first = [b for b in solutions(p, alpha, pi, tau) if check(p, b)]
    lifts = list(solutions(p, alpha, pi, tau, (p, first))) if first else []
    if p != 2:
        assert not lifts
        return [bundle(p, b, alpha, pi) for b in first]
    second = [b for b in lifts if check(4, b)]
    for b in solutions(2, alpha, pi, tau, (4, second)) if second else []:
        assert not check(8, b)
    return [
        [bundle(n, b, alpha, pi) for b in words]
        for n, words in ((2, first), (4, second))
    ]


def t2_d5(part, pi, tau):
    # The two hand classifications. Negative-quinary characters may
    # be scaled to start with 1. Binary ones may start with 0.
    t2 = []
    for ones in combinations(range(1, 12), 6):
        z = tuple(int(i in ones) for i in R)
        if all(z[pi[i]] == z[tau[i]] for i in R):
            t2.append((2, z, tuple(z[j] for j in pi), 0))
    d5 = []
    for vals in product(range(1, 5), repeat=len(part) - 1):
        z = tuple(
            x for k, m in zip((1,) + vals, part) for _ in range(m) for x in (k, 5 - k)
        )
        if z.count(1) == 3:
            d5.append((5, z, z, 0))
    return t2, d5


def verify(part):
    pi, tau = mates(part)
    t3 = surviving(3, 4, pi, tau)
    t5 = surviving(5, 4, pi, tau)
    d2, d4 = surviving(2, -3, pi, tau)

    assert len(t3) == 36 * (part == (3, 1, 1, 1))
    for _, z, y, b in t3:
        assert b == 0 and sorted(z) == sorted([0, 1, 2] * 4)
        assert z[6::2] == z[7::2] and len(set(z[6::2])) == 3
    assert len(t5) == 72 * (part == (3, 3))
    for _, z, y, b in t5:
        assert b == 0 and sorted(z) == sorted([1, 2, 3, 4] * 3)

    assert len(d2) == {(6,): 6, (3, 3): 18}.get(part, 0)
    assert len(d4) == {(6,): 12, (3, 3): 72}.get(part, 0)
    for _, z, y, b in d4:
        assert b == 0
        offset = 2 if 2 in z else 0
        x = tuple((a + offset + 1) % 4 - 1 for a in z)
        w = tuple((a + offset + 1) % 4 - 1 for a in y)
        assert sorted(x) == sorted([-1, 0, 1] * 4) == sorted(w)
        assert all(w[i] == x[i] + x[pi[i]] and x[i] == w[i] + w[tau[i]] for i in R)

    # Independent residual characters must be compatible in joint colors.
    def together(*args):
        return compatible(args, pi, tau)

    d2 = [d for d in d2 if sum(d[1]) == 4]
    for a, c in product(d4, d2):
        if len({(x + y) % 2 for x, y in zip(a[1], c[1])}) > 1:
            assert not together(a, c)
    if t5 or t3:
        t2, d5 = t2_d5(part, pi, tau)
        assert all(not together(a, b) for a, b in product(t2, d5))
        for f in t5:
            if f[1][0] != 1:
                continue
            assert all(not together(f, d) for d in d5)
            assert all(not together(f, a, b) for a, b in product(t2, d2))
    print(part, len(t3), len(t5), len(d2), len(d4))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    print("half-lengths, T3, T5, D2 (weight four), D4")
    for part in partitions():
        verify(part)
