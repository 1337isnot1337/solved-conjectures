"""Exact checks for continuing a short exchange on Erdős #36."""

import sys
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from check_plateau_exchanges import correlate_heights
from check_real_exchange_cutoff import corr, exchange, require
from check_reverse_end_transfer import combine, data, endpoints, orient, radius, reverse


def bends(a):
    c, _, K = data(a)
    L = len(a)

    def f(i):
        return c.get(-abs(i), 0) + max(-i, 0)

    T = {i: f(i - 1) + f(i + 1) - 2 * f(i) for i in range(L)}
    cuts = [i for i in range(L) if T[i]]
    bounds = [F(0), F(0)]
    for l in K:
        if l < 1 or l - 1 in K or l + 1 not in K:
            continue
        u = l + 1
        while u + 1 in K:
            u += 1
        if any(T[i] > 0 for i in range(l, u + 1)):
            return None
        left = max(i for i in cuts if i <= l)
        right = next((i for i in cuts if i >= u), None)
        if T[left] > 0 or (right is not None and T[right] > 0):
            return None
        # A sentinel beyond all finite intervals gives the same minimum as infinity.
        for x, y in zip(cuts, cuts[1:] + [4 * L]):
            if x >= u or y <= l:
                continue
            for j in (1, 2):
                b = min(F(u - l, 2), F(u - x, j + 1), F(y - l, j + 1), F(y - x, 2 * j))
                bounds[j - 1] = max(bounds[j - 1], b)
    return bounds


def fine(a, Q):
    return [x for v in a for x in [v] * Q]


def values(a, w, den):
    v = combine(a, w)
    z = [x * den + y for x, y in zip(a, v, strict=True)]
    require(min(z) >= 0 and max(z) <= den and sum(z) * 2 == len(z) * den, "box")
    return z, dict(enumerate(correlate_heights(z, den), 1 - len(z)))


def check_word(word, Q, direct=False):
    raw = orient(list(map(int, word)))
    require(2 * sum(raw) == len(raw), "mass")
    c, m, K = data(raw)
    a = fine(raw, Q)
    L = len(a)
    n = L // 2
    q, h = a.index(0), a[::-1].index(1)
    D = L - 1 - q - h
    require(endpoints(raw, K), "coverage")
    if direct:
        T = [0] * L
        T[q] = 1
        T[L - 1 - h] = -1
        require(Q == 2 and exchange(a, D) == T, "direct")
        H = {i: c[-i - 1] + c[-i + 1] - 2 * c[-i] for i in range(1, len(raw))}
        interior = [i for i in K if i > 0 and i - 1 in K and i + 1 in K]
        require(
            any(H[i] > 0 for i in interior)
            and all(4 * H[i - 1] + 5 * H[i] + 4 * H[i + 1] < 0 for i in interior),
            "theta",
        )
        den = 13 * 2**20
        w = Counter({i: 1 for i in range(1, h + 1)})
        w[1] = den // 1024
        w[2] = 4 * den // 13
        long = {D: 1}
        kind = "direct"
    else:
        b = bends(raw)
        require(b and b[1] * Q < h - 1, "threshold")
        require(c[len(raw) - 1 - (q + h) // Q] > 0, "positive count")
        kind, long, _ = reverse(a, q, h)
        den = 16 ** (4 * h)
        w = Counter({s: den // (16 ** (h - 1 + s)) for s in range(1, h)})
    require(
        2 * sum(w.values()) < den and (direct or max(w.values()) * n < den),
        "weight bounds",
    )
    target = m * Q * den**2
    z, counts = values(a, w, den)
    old = [k for k, v in counts.items() if v == target]
    require(max(counts.values()) == target and old and max(old) < -h, "seed")
    if not direct:
        w[h] = 1
    w.update(long)
    z, counts = values(a, w, den)
    keep = {k for k, v in counts.items() if v == target}
    require(max(counts.values()) <= target and keep <= set(old), "after transfer")
    base = keep.copy()
    first = {}
    b = [den - x for x in z]
    for s in range(h + 1, L):
        if not keep:
            break
        row = exchange(a, s)
        for k in list(keep):
            y = corr(row, b, k) - corr(z, row, k)
            require(y <= 0, ("slope", k, s, y))
            if y < 0:
                first[k] = s, y
                keep.remove(k)
    require(not keep, "late")
    if word == "11010000001100000111101111101010":
        # Starting the tail at degree one fails here at degree two.
        require(first[-103] == (10, -1), "first late slope")
        nine = exchange(a, 9)
        cost = -corr(nine, nine, -103)
        require(cost * den > 1, "premature square")
        print("premature square", cost)
    top = max([s - h for s, y in first.values()] + [0])
    R = 2**16 * den**2
    scale = den * R ** (2 * top)
    signed = Counter({i: x * R ** (2 * top) for i, x in w.items()})
    for t in range(1, top + 1):
        signed[h + t] += scale // R ** (top + t)
    if direct:
        weights = signed
    else:
        weights = {s: scale - n * signed[s] for s in range(1, L)}
        scale *= n
    require(min(weights.values()) >= 0, "ordinary")
    _, counts = values(a, weights, scale)
    peak = max(counts.values())
    require(peak < m * Q * scale**2, "peak")
    at = [k for k, v in counts.items() if v == peak]
    print(
        word,
        Q,
        kind,
        bends(raw),
        K,
        len(old),
        len(base),
        top,
        at,
        sorted((k, s) for k, (s, y) in first.items())[:5],
    )
    return len(base), top


def measure(a, stats):
    bounds = bends(a)
    if bounds is None:
        return
    c, _, K = data(a)
    h = a[::-1].index(1)
    if not any(i > 0 and i + 1 in K for i in K):
        return
    stats["eligible"] += 1
    stats["both"] += int(any(i < 0 and i + 1 in K for i in K))
    W = max(
        2 * radius(k, K) + int(k + radius(k, K) + 1 in K or k - radius(k, K) - 1 in K)
        for k in K
        if k > 0
    )
    if bounds[1] < F(W, 4):
        stats["shorter"] += 1
    if bounds[1].denominator == 3:
        stats["third"] += 1
    if bounds[1] < h:
        stats["below"] += 1
        stats["long"] += int(any(k < 0 and radius(k, K) >= 2 * h for k in K))
        stats["linear too long"] += int(bounds[0] >= h)

    def f(i):
        return c.get(-abs(i), 0) + max(-i, 0)

    B = [i for i in range(len(a)) if f(i + 1) + f(i - 1) != 2 * f(i)]
    for j, b in enumerate(bounds, 1):
        # All candidate meeting points are multiples of 1/12.
        observed = F(0)
        for k in K:
            if k < 1 or k + 1 not in K:
                continue
            l = k
            u = k + 1
            while l - 1 in K:
                l -= 1
            while u + 1 in K:
                u += 1
            for t in range(12):
                x = k * 12 + t
                edge = min(x - 12 * l, 12 * u - x)
                bend = min(abs(x - 12 * y) for y in B)
                observed = max(observed, min(F(edge, 12), F(bend, 12 * j)))
        require(observed == b, ("radius", a, b, observed))
        if b >= h:
            continue
        # First available twelfth above the threshold.
        raw = 12 * b
        require(raw.denominator == 1, "cutoff grid")
        H = int(raw) + 1
        word = fine(a, 12)
        den = 16 ** (2 * H)
        w = {s: 16 ** (H - s) for s in range(1, H + 1)}
        if j == 1:
            x = combine(word, w)
            blue = [1 - t for t in word]
            for k in K:
                if k <= 0:
                    continue
                for i in range(12 if k + 1 in K else 1):
                    v = 12 * k + i
                    require(corr(x, blue, v) < corr(word, x, v), "strict first order")
            stats["slopes"] += 1
        else:
            _, counts = values(word, w, den)
            require(
                max(value for k, value in counts.items() if k >= 0)
                < 12 * max(c.values()) * den**2,
                ("finite above", a, b),
            )
            stats["peaks"] += 1


def main():
    third = list(map(int, "1100011010"))
    require(
        bends(third) == [1, F(2, 3)] and data(third)[2] == [1, 2, 3], "third example"
    )
    raw = fine(third, 12)
    for H in (8, 9):
        den = 16 ** (2 * H)
        _, counts = values(raw, {s: 16 ** (H - s) for s in range(1, H + 1)}, den)
        peak = max(v for k, v in counts.items() if k >= 0)
        require((peak < 12 * den**2 * data(third)[1]) == (H == 9), "exact cutoff")
    stats = Counter()
    for n in range(2, 9):
        for xs in combinations(range(1, 2 * n - 1), n - 1):
            a = [0] * (2 * n)
            for i in (0, *xs):
                a[i] = 1
            stats["words"] += 1
            measure(orient(a), stats)
    require(
        stats
        == Counter(
            {
                "words": 4706,
                "eligible": 797,
                "below": 795,
                "third": 150,
                "both": 74,
                "linear too long": 48,
                "shorter": 35,
                "long": 8,
                "slopes": 747,
                "peaks": 795,
            }
        ),
        "threshold counts",
    )
    print(stats)
    for w in (
        "11010000001100000111101111101010",
        "110010100010000011111101110010",
        "110000001100001111111101000110",
    ):
        check_word(w, 8)
    for w in (
        "11001101011110000000101110",
        "1100101000000111010001001111011110",
        "1000111011011111100000000010110110",
    ):
        check_word(w, 2, True)


if __name__ == "__main__":
    main()
