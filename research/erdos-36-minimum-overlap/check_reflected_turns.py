"""Exact author checks of the reflected moves in reflected-turns.md."""

import sys
from collections import Counter
from fractions import Fraction
from itertools import combinations
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from check_monotone_runs import data, qualifies
from check_propagating_changes import endpoints, radius, solve
from check_real_exchange_cutoff import corr, exchange, require, slope

WORD = "100110011111110000100001"
UNEQUAL = "11100000001100111111100001"


def read(a, k):
    return a if k > 0 else a[::-1]


def depth(a, k):
    return read(a, k)[::-1].index(0)


def locally_flat(a, k, d, K):
    j = abs(k)
    return radius(k, K) >= d and len(set(read(a, k)[j - d : j + d])) <= 1


def turn(a, k):
    x = read(a, k)
    j = abs(k)
    return x[-2 - j] - x[-1 - j]


def marked(a, K, sign):
    h = depth(a, sign)
    out = set()
    for k in K:
        x = read(a, k)
        i = abs(k)
        if sign * k > 0 and locally_flat(a, k, h, K):
            out.add(x[-1 - i] - x[-i])
    return out - {0}


def triple(a):
    return [v for v in a for _ in range(3)]


def mirror(a, s):
    size = len(a)
    b = a[::-1] + a + a[::-1]
    return [b[i - s] + b[i + s] - 2 * b[i] for i in range(size, 2 * size)]


def signal(a, k, g):
    x = read(a, k)
    v = read(g, k)
    j = abs(k)
    return v[1] * (x[j] - x[j + 1]) - v[-2] * (x[-2 - j] - x[-1 - j])


def moves(a, K, which):
    r = 1 + max(radius(k, K) for k in K)
    u = {4 * s + 1: mirror(a, s) for s in range(1, r + 1)}
    for d in {depth(a, 1), depth(a, -1)}:
        if d > r:
            continue
        g = [0] * len(a)
        for sign in which:
            if depth(a, sign) == d:
                i, t = (-1, -2) if sign == 1 else (0, 1)
                g[i] -= 1
                g[t] += 1
        for k in K:
            if not locally_flat(a, k, d - 1, K):
                continue
            v = signal(a, k, g)
            require(slope(a, k, g) <= v <= 0, "end slope")
            j = abs(k)
            x = read(a, k)
            if depth(a, k) == d and x[j] == x[j + 1] and turn(a, k) > 0:
                require(v < 0, "rise detection")
            if d == 1 and any(g) and j in {1, len(a) - 3, len(a) - 2}:
                require(v < 0, "short-end product")
        if any(g):
            u[4 * d - 2] = g
    for k in K:
        if slope(a, k, u[5]) > 0:
            require(2 in u and signal(a, k, u[2]) < 0, "unit rise")
    return dict(sorted(u.items()))


def leading(a, K, u):
    touched = set()
    for v in u.values():
        require(sum(v) == 0, "unbalanced")
        for i, b in enumerate(v):
            if b and i not in touched:
                require((1 - 2 * a[i]) * b > 0, "outward")
                touched.add(i)
    first = {}
    for k in K:
        p = Counter()
        for h, x in u.items():
            p[h] += slope(a, k, x)
            for j, y in u.items():
                p[h + j] -= corr(x, y, k)
        h = min(i for i, v in p.items() if v)
        require(p[h] < 0, ("leading coefficient", a, k, h, p[h]))
        first[k] = h, p[h]
    return first


def enumerate_words(limit=16):
    totals = Counter()
    for n in range(2, 1 + limit // 2):
        for chosen in combinations(range(1, 2 * n - 1), n - 2):
            a = [1] + [0] * (2 * n - 2) + [1]
            for i in chosen:
                a[i] = 1
            totals["words"] += 1
            c, m, K = data(a)
            if any(slope(a, k, exchange(a, 1)) > 0 for k in K):
                continue
            totals["weak"] += 1
            signs = {s: marked(a, K, s) for s in [-1, 1]}
            if any(len(v) > 1 for v in signs.values()):
                require(
                    max(slope(a, k, exchange(a, 2)) for k in K) < 0, "remaining word"
                )
                totals["remaining by V2"] += 1
                continue
            totals["covered"] += 1
            totals["outside earlier test"] += int(not qualifies(a, c, m))
            which = {s for s, v in signs.items() if 1 in v}
            totals["with correction"] += int(bool(which))
            b = triple(a)
            F = [3 * k for k in K] + [
                3 * k + i for k in K if k + 1 in K for i in (1, 2)
            ]
            u = moves(b, F, which)
            lead = leading(b, F, u)
            totals["contacts"] += len(F)
            totals["by product"] += sum(i % 4 == 3 for i, _ in lead.values())
    return dict(totals)


def profile(a, K, m, u, ordinary):
    L = len(a)
    n = L // 2
    t = Fraction(1, 16)
    v = [
        sum(t**h * x for h, x in zip(u, row, strict=True))
        for row in zip(*u.values(), strict=True)
    ]
    f = [x + y for x, y in zip(a, v, strict=True)]
    require(0 <= min(f) and max(f) <= 1 and sum(f) == n, "profile")
    if ordinary:
        V = [exchange(a, s) for s in range(1, L)]
        coeffs = [solve(V, b) for b in u.values()]
        weights = [
            Fraction(1, n) - sum(t**h * w for h, w in zip(u, row, strict=True))
            for row in zip(*(x for x, _ in coeffs), strict=True)
        ]
        require(min(weights) >= 0, "nonnegative")
        for i, b in enumerate(a):
            require(
                b + sum(w * col[i] for w, col in zip(weights, V, strict=True))
                == 1 - f[i],
                "complement",
            )
        print("rank", len(coeffs[0][1]), "minimum weight", min(weights))
    c, p, _ = data(f)
    require(p < m and max(c[k] for k in K) == p, "strict decrease")
    print("peak drop", m - p)


def main():
    a = list(map(int, WORD))
    c, m, K = data(a)
    require(
        m == 6
        and K == [-2, 2, *range(6, 13)]
        and endpoints(a, K)
        and not qualifies(a, c, m),
        "first example",
    )
    require(max(slope(a, k, exchange(a, 1)) for k in K) == 0, "weak")
    u = moves(a, K, {-1, 1})
    require(slope(a, 10, u[9]) == 1, "rise")
    full = leading(a, K, u)
    require(
        full[10] == (7, -1) and max(h for h, _ in full.values()) == 9,
        "early correction",
    )
    u = {h: v for h, v in u.items() if h <= 9}
    require(leading(a, K, u) == full, "truncated")
    print("first", full)
    profile(a, K, m, u, True)
    w = list(map(int, UNEQUAL))
    c, m, K = data(w)
    require(
        m == 7
        and K == [-12, -11, -7, 3, 4, 5, 6, 7]
        and endpoints(w, K)
        and not qualifies(w, c, m),
        "second example",
    )
    require(
        max(slope(w, k, exchange(w, 1)) for k in K) == 0
        and marked(w, K, 1) == {1}
        and not marked(w, K, -1),
        "unpaired",
    )
    b = triple(w)
    _, p, F = data(b)
    u = moves(b, F, {1})
    first = leading(b, F, u)
    require(slope(b, 15, u[17]) == 1 and first[15] == (15, -1), "product on tripling")
    profile(b, F, p, u, False)
    a = list(map(int, "10101101100000111001"))
    _, m, K = data(a)
    require(
        m == 5 and K == [-4, -2, -1, 1, 2, 3, 4] and endpoints(a, K), "third example"
    )
    u = moves(a, K, {-1, 1})
    lead = leading(a, K, u)
    require(slope(a, 3, u[5]) == 1 and max(h for h, _ in lead.values()) == 5, "hot")
    print("third", lead)
    profile(a, K, m, {h: v for h, v in u.items() if h <= 5}, True)
    print(enumerate_words())


if __name__ == "__main__":
    main()
