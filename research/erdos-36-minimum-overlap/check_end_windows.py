"""Exact checks for end-windows.md, with no numerical optimization."""

import sys
from collections import Counter
from itertools import product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_short_continuation import (
    combine,
    corr,
    data,
    endpoints,
    exchange,
    fine,
    radius,
    require,
    values,
)

WITNESS = "111100000000010111110111100010"
SHIFTED = "111010000000010110111001111010"
MIXED = "11111000101010000000000001111111101111010100"


def transfer(a, q, h):
    e = len(a) - 1
    b = [1 - x for x in a[::-1]]
    require(2 * q < len(a) and h * 2 < q and not any(b[h : q - h]), "window")
    z = [1 - b[q - 1 - i] if i < h else 1 for i in range(q)] + [0]
    long = {e - i: z[i + 1] - z[i] for i in range(q) if z[i + 1] != z[i]}
    want = [0] * len(a)
    right = []
    for v in range(q - h, q):
        i = v if b[v] else q - 1 - v
        want[v] += 1
        want[e - i] -= 1
        right.append(i)
    require(combine(a, long) == want, "signed columns")
    for i in right:
        require(b[i] and any(not b[v] for v in range(max(0, i - h), i + h + 1)), "room")
    return long, right


def windows():
    stats = Counter()
    for h in range(1, 9):
        for q in range(2 * h + 1, 4 * h + 1):
            for mask in product(range(2), repeat=h):
                suffix = [1 - x for x in mask[::-1]] + [1] * (q - 2 * h) + [0] * h
                a = [1] * q + [0] * sum(suffix) + [1] * (q - sum(suffix)) + suffix
                _, right = transfer(a, q, h)
                stats["all"] += 1
                if min(mask) != max(mask) and q <= 3 * h:
                    low = max(i for i in right if i < h)
                    high = min(i for i in right if i >= h)
                    require(high - low <= 2 * h + 1, "bridging pair")
                    stats["mixed"] += 1
    print(stats)


def exposure():
    # Test the unpaired positive samples against the corresponding negative ones.
    count = 0
    for Q in range(1, 6):
        for h in range(Q, 7 * Q, Q):
            for delta in range(Q, h + 1, Q):
                if 2 * delta > h + Q:
                    continue
                for s in range(h + 1, h + delta + 1):
                    end = h + delta - s
                    for i in range(h, s):
                        for v in range(i - h, end + 1):
                            p = i - v
                            if 2 * p >= s:
                                continue
                            u = 2 * i - s - v
                            require(
                                i - h <= u < v and end - u < Q and i - u == s - p,
                                "mirror",
                            )
                            count += 1
    print("mirrored", count)


def obstruction():
    for q in range(4, 81):
        k = 2 * q
        A = [1] * q + [0] * q
        B = [1, 0] + [1] * (q - 1) + [0] * (q - 1)
        y = [-1 if i < 3 else 1 + 2 * (i == q + 2) for i in range(k)]
        z = [
            1 - 2 * (i >= 3) + 2 * (i >= 4) - 2 * (i >= 5) + 2 * (i >= q)
            for i in range(k)
        ]
        for a, weights in ((A, y), (B, z)):
            for i, v in enumerate(weights):
                if v <= 0:
                    require(i + 1 < k and all(a[max(0, i - 1) : i + 2]), "fixed")
        for d in range(k):
            cost = sum((y[i] + z[d - i]) * (A[i] + B[d - i] - 1) for i in range(d + 1))
            require(cost == 0, "orthogonal")

    a = list(map(int, WITNESS))
    c, m, K = data(a)
    require(a[:8] == [1] * 4 + [0] * 4 and a[-8:] == list(map(int, "11100010")), "ends")
    require(endpoints(a, K) and K == [-12, -11, -10, -9, -8, 4, 5, 7, 8], "contacts")
    require(all(c[i] > c[-i] for i in range(1, 8)) and c[8] == c[-8], "first return")
    _, C = values(a, {2: 1}, 32)
    require(max(C.values()) == 8188 and m == 8, "escape at two")


def concrete(word):
    raw = list(map(int, word))
    c, m, K = data(raw)
    require(endpoints(raw, K), "coverage")
    require(
        all(
            c[-i - 1] + c[-i + 1] < 2 * c[-i]
            for i in K
            if i > 0 and i + 1 in K and i - 1 in K
        ),
        "positive triples",
    )
    a = fine(raw, 4)
    L = len(a)
    n = L // 2
    q, h = a.index(0), a[::-1].index(1)
    require(q <= 3 * h and any(k < 0 and radius(k, K) * 4 >= 2 * h for k in K), "width")
    long, right = transfer(a, q, h)
    require(q == 3 * h == 12 or min(right) < h <= max(right), "regime")
    R = 2**12
    den = R**5
    w = Counter({i: 1 for i in range(1, h + 1)})
    w[2] = R**4
    w[3] = R**2
    require(2 * sum(w.values()) < den and max(w.values()) * n < den, "kernel")
    target = 4 * m * den**2
    _, C = values(a, w, den)
    old = {k for k, x in C.items() if x == target}
    require(old and max(old) < -h and max(C.values()) == target, "seed")
    w.update(long)
    z, C = values(a, w, den)
    keep = {k for k, x in C.items() if x == target}
    require(keep <= old and max(C.values()) <= target, "transfer")
    if word == SHIFTED:
        require(
            len(old) == 17 and keep == {-32} and right == [8, 9, 10, 11],
            "shifted window",
        )
        f = [1 - a[-1 - 32 - v] for v in range(5)]
        terms = [f[v] * (w[4 - v] - w[1 + v]) for v in range(4)]
        require(
            f[4] == 0 and terms[2] > 0 and terms[2] == -terms[1] and sum(terms) == 0,
            "exposed",
        )
    else:
        require(len(old) == (5 if word == MIXED else 9) and not keep, "early transfer")
    base = keep.copy()
    b = [den - x for x in z]
    top = 0
    for s in range(h + 1, L):
        if not keep:
            break
        V = exchange(a, s)
        top = s - h
        for k in list(keep):
            slope = corr(V, b, k) - corr(z, V, k)
            require(slope <= 0, ("slope", k, s, slope))
            if slope < 0:
                keep.remove(k)
    require(not keep, "survivors")
    D = 2**16 * den**2
    scale = den * D ** (2 * top)
    x = Counter({i: v * D ** (2 * top) for i, v in w.items()})
    for t in range(1, top + 1):
        x[h + t] += scale // D ** (top + t)
    ordinary = {s: scale - n * x[s] for s in range(1, L)}
    require(min(ordinary.values()) >= 0, "sign")
    _, C = values(a, ordinary, n * scale)
    require(max(C.values()) < 4 * m * (n * scale) ** 2, "full peak")
    print(
        word,
        K,
        "old",
        len(old),
        "base",
        len(base),
        "top",
        top,
        "right",
        right,
        "distances",
        long,
        sorted(base)[:12],
    )


if __name__ == "__main__":
    windows()
    exposure()
    obstruction()
    for w in [MIXED, SHIFTED, "111010010100000000111110111010"]:
        concrete(w)
