"""Exact checks for intermediate-distances.md in the Erdos 36 campaign."""

import sys
from collections import Counter
from itertools import pairwise
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_short_continuation import (
    combine,
    corr,
    data,
    endpoints,
    exchange,
    fine,
    require,
    values,
)

A4 = "111100000000000001110111100110100111111011100010"
A5 = "11111000000000000000011101111011011000111110111111000010"
A6 = "1111110000001111000000000000000011110111111111111110000010"
A8 = "1111111100000000000000000011011011111111011111111000000010"
SHORTER = "11111000110000010000100010000111111101111111000010"


def design(q, Q, L, short, d):
    # The initial weights have denominator d. Epsilon is 1/d^2.
    den = d**16
    w = Counter({i: v * d**15 for i, v in short.items()})
    eps = d**14
    extra = {s: (eps if s == q else d**10 if s == 2 else d**6) for s in range(2, q + 1)}
    w.update({s * Q: v for s, v in extra.items()})
    K = {0: den - 2 * sum(w.values())}
    for i, v in w.items():
        K[i] = K[-i] = v
    require(min(K.values()) > 0, "probability")
    y = Counter({0: -eps, q - 1: eps - 1, q: eps + 1, q + 1: -eps})
    tr = {L - (i + 1) * Q: -v for i, v in y.items()}
    left = Counter({i: eps for i in range(q - 2)})
    left.update({q: eps, q - 2: 1, q - 1: -1})
    right = Counter({i: eps for i in range(1, q)})
    right.update({0: -1, q: 1})
    el = left.copy()
    er = right.copy()
    for s, v in extra.items():
        er[1] -= v
        er[1 - s] += v
    return den, w, K, tr, left, right, el, er


def blocks(K, E, Q):
    # Convolve K with the repeated native blocks by taking differences.
    dx = Counter()
    for i, t in E.items():
        for s, v in K.items():
            dx[i * Q + s] += v * t
            dx[(i + 1) * Q + s] -= v * t
    lo, hi = min(dx), max(dx)
    v = 0
    part = [0]
    for i in range(lo, hi):
        v += dx[i]
        part.append(part[-1] + v)
    require(v + dx[hi] == 0, "support")
    require(
        all(part[min(hi - lo, i + Q)] > part[max(0, i)] for i in range(1 - Q, hi - lo)),
        "blocks",
    )
    return sum(y < x for x, y in pairwise(part))


def test_ends(raw, Q, short, d):
    q = raw.index(0)
    require(q >= 4 and len(raw) >= 4 * q and 2 * sum(raw) == len(raw), "word")
    require(
        not any(raw[q : 2 * q - 2])
        and raw[-2 * q :] == [1] * (q - 1) + [0] * (q - 1) + [1, 0],
        "strips",
    )
    a = fine(raw, Q)
    L = len(a)
    den, w, K, tr, left, right, el, er = design(q, Q, L, short, d)
    want = [0] * L
    for i in range(q + 1):
        for j in range(i * Q, (i + 1) * Q):
            want[j] = left[i]
            want[-1 - j] = -right[i]
    require(combine(a, tr) == want, "end amounts")
    full = w.copy()
    full.update(tr)
    require(max(full.values()) * L < 2 * den, "complement")
    inc = combine(a, full)
    require(
        all(
            0 <= x * den + v <= den and abs(v) < den
            for x, v in zip(a, inc, strict=True)
        )
        and sum(inc) == 0,
        "box",
    )
    for k, B, E in [(1, a, el), (-1, [1 - v for v in reversed(a)], er)]:
        # Compare the actual change in the end color to the ideal convolution.
        for i in range(-q * Q, (q + 1) * Q):
            ideal = sum(v * B[i - s] for s, v in K.items() if i - s >= 0) + sum(
                v for s, v in K.items() if i - s < 0
            )
            actual = den if i < 0 else k * inc[i if k == 1 else -1 - i] + B[i] * den
            require(
                actual - ideal == E[i // Q],
                ("boundary", k, i, actual - ideal, E[i // Q]),
            )
    require(blocks(K, el, Q) == 0, "left")
    neg = blocks(K, er, Q)
    return a, den, w, full, neg


def overlaps(a, q, Q, C, short, d):
    L = len(a)
    H = q * Q
    _, _, K, _, _, _, el, er = design(q, Q, L, short, d)

    def conv(x, y):
        result = Counter()
        for i, v in x.items():
            for j, u in y.items():
                result[i + j] += v * u
        return result

    def spread(E):
        return {i * Q + j: v for i, v in E.items() for j in range(Q)}

    f, _, _ = data(a)
    kk = conv(K, K)
    kl = conv(K, spread(el))
    kr = conv(K, spread(er))
    count = 0
    for j in range(2 * H + 2 * Q, L - 2 * H - 2 * Q + 1):
        cur = sum(v * f[-j - i] for i, v in kk.items())
        cur -= sum(v * a[j + i] for i, v in kl.items())
        cur -= sum(v * (1 - a[-1 - j - i]) for i, v in kr.items())
        require(C[-j] == cur, "exact identity")
        count += 1
    return count


def examples(word, Q):
    raw = list(map(int, word))
    _, m, contacts = data(raw)
    require(endpoints(raw, contacts) or Q == 1, "coverage")
    q = raw.index(0)
    d = 2**60
    sw = {1: 1, 2: 2**48, 3: 2**24, 4: 1} if Q == 4 else {1: 2**48}
    a, den, _, full, neg = test_ends(raw, Q, sw, d)
    _, I = values(a, sw, d)
    old = {k for k, v in I.items() if v == m * Q * d * d}
    require(max(I.values()) == m * Q * d * d and old and max(old) < -Q, "initial")
    z, C = values(a, full, den)
    identity = overlaps(a, q, Q, C, sw, d)
    target = m * Q * den**2
    keep = {k for k, v in C.items() if v == target}
    require(max(C.values()) <= target and keep <= old, "combined")
    start = sorted(keep)
    top = 0
    b = [den - i for i in z]
    for s in range(q * Q + 1, len(a)):
        if not keep:
            break
        top = s - q * Q
        row = exchange(a, s)
        for k in list(keep):
            B = corr(row, b, k) - corr(z, row, k)
            require(B <= 0, ("slope", s, k, B))
            if B < 0:
                keep.remove(k)
    require(not keep, "finite radius")
    R = 2**16 * den
    scale = den * R ** (2 * top)
    x = Counter({i: v * R ** (2 * top) for i, v in full.items()})
    for t in range(1, top + 1):
        x[q * Q + t] += scale // R ** (top + t)
    n = len(a) // 2
    ordinary = {s: scale - n * x[s] for s in range(1, len(a))}
    require(min(ordinary.values()) >= 0, "sign")
    _, C = values(a, ordinary, n * scale)
    require(max(C.values()) < m * Q * (n * scale) ** 2, "peak")
    require(
        (len(old), len(start), top)
        == {48: (13, 0, 0), 56: (13, 0, 0), 50: (21, 0, 0), 144: (16, 4, 2)}.get(
            len(raw), (25 if q == 6 else 21, 0, 0)
        ),
        "counts",
    )
    print(q, len(raw), len(old), start, top, neg, identity, flush=True)


def scan():
    d = 2**24
    checked, negative = 0, 0
    for q in range(4, 37):
        for Q in (1, 2, 3, 4, 7):
            for r in (0, 1, 2):
                left = [1] * q + [0] * (q - 2) + [int(r >= 1), int(r == 2)]
                right = [1] * (q - 1) + [0] * (q - 1) + [1, 0]
                raw = left + [0] * (2 + r) + [1] * (2 - r) + right
                sw = {i: 1000 * (i + 1) for i in range(1, Q + 1)}
                _, _, _, _, neg = test_ends(raw, Q, sw, d)
                checked += 1
                negative += int(neg > 0)
    require((checked, negative) == (495, 396), "grid totals")
    print(checked, negative)


if __name__ == "__main__":
    for w in [A4, A5, A6, A8, SHORTER]:
        examples(w, 4)
    base = "".join(8 * c for c in "110000011000111110")
    examples("11110000" + base[8:-8] + "11100010", 1)
    scan()
