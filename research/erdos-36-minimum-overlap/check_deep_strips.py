"""Exact checks for deep-strips.md in the Erdos 36 campaign."""

import sys
from collections import Counter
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

A = "1111111100000000000000010010101111111011111110000010"
B = "1111111110000000000000000000101011111110111111111100000010"
C = "11111111110000000000010000000000001011111111111111111100000010"


def rows(h, r, b, k):
    require(1 <= r <= h and h + r < k < b - r and b >= 2 * h + 2 * r, "parameters")
    q = b + k
    H = b + h
    return [1] * q + [0] * H, [1] * h + [0] * r + [1] * b + [0] * (q - r)


def construction(args, Q, raw, short, d):
    h, r, b, k = args
    l, u = rows(*args)
    q, H, D = b + k, b + h, b + h + r - 1
    p = q + H
    require(
        len(raw) >= 2 * p
        and raw[:p] == l
        and [1 - t for t in raw[::-1][:p]] == u
        and 2 * sum(raw) == len(raw),
        "ends",
    )
    a = fine(raw, Q)
    L = len(a)
    # All amounts below have common denominator d^14.
    den = d**14
    t, x, y = d**10, d**2, 1
    new = {s: (t if s == H else x) for s in range(h + 1, H + 1)}
    w = Counter({i: v * d**13 for i, v in short.items()})
    w.update({s * Q: v for s, v in new.items()})
    K = {0: den - 2 * sum(w.values())}
    for s, v in w.items():
        K[s] = K[-s] = v
    require(min(K.values()) > 0, "kernel")
    z = Counter({D: y})
    for i in range(k - h, -1, -1):
        z[i] = -sum(v * u[j - i] for j, v in z.items() if j > i)
    coeff = Counter({k - 1: t, k + h + r - 1: -t, q - 1: t, p - 1: -t})
    coeff.update(z)
    long = {L - (i + 1) * Q: -v for i, v in coeff.items()}
    E, F = Counter(), Counter()
    for i in range(p):
        if i < q:
            E[i] = t * int(
                i >= k - h
                and u[q - 1 - i]
                and not (q - 1 - i < r or k + r <= i < k + h + r)
            )
            if k - h < i <= D:
                E[i] += y * u[D - i]
        else:
            E[i] = t * int(p - h - r <= i < p - h)
        if i < H and not k <= i < k + h + r:
            F[i] = t
        if i <= D and u[i]:
            F[i] += sum(v for j, v in z.items() if j >= i)
    inc = combine(a, long)
    require(
        inc
        == fine([E[i] for i in range(p)], Q)
        + [0] * (L - 2 * p * Q)
        + fine([-F[i] for i in reversed(range(p))], Q),
        ("amounts", args),
    )
    for s, v in new.items():
        for i in range(h, min(s, h + r)):
            F[i] -= v
            F[i - s] += v
    full = w.copy()
    full.update(long)
    require(max(full.values()) * L < 2 * den, "reserve")
    change = combine(a, full)
    require(
        sum(change) == 0
        and all(
            abs(v) < den and 0 <= den * i + v <= den
            for i, v in zip(a, change, strict=True)
        ),
        "box",
    )

    # Compare the full-line kernel formula to the actual profile on and off the board.
    def load(row, i):
        return row[i] if 0 <= i < L else int(i >= L)

    c = [1 - v for v in a]
    for i in range(-H * Q, L + H * Q):
        val = (
            sum(v * load(c, i - s) for s, v in K.items())
            - E[i // Q]
            + F[(L - 1 - i) // Q]
        )
        actual = den * load(c, i) - (change[i] if 0 <= i < L else 0)
        require(val == actual, ("rows", args, i, val, actual))
    res = []
    for amounts, start, end in ((E, k - h, p - h - 1), (F, h - H, D)):
        support = [i for i, v in amounts.items() if v]
        require(
            min(support) == start
            and max(support) == end
            and amounts[start] > 0
            and amounts[end] > 0,
            "extremes",
        )
        dx = Counter()
        for i, z0 in amounts.items():
            for s, v in K.items():
                dx[i * Q + s] += z0 * v
                dx[(i + 1) * Q + s] -= z0 * v
        z0 = 0
        out = {}
        for i in range((start - H) * Q, (end + 1 + H) * Q):
            z0 += dx[i]
            require(z0 > 0, ("convolution", args, Q, i))
            out[i] = z0
        res.append(out)
    return a, den, full, K, res


def scan():
    count = 0
    for h in range(1, 7):
        for r in range(1, h + 1):
            for b in (2 * h + 2 * r, 2 * h + 2 * r + 3, 3 * h + 2 * r + 7):
                for k in sorted({h + r + 1, (h + b) // 2, b - r - 1}):
                    if not h + r < k < b - r:
                        continue
                    l, u = rows(h, r, b, k)
                    raw = (
                        l
                        + [0] * (2 * (k - h))
                        + [0, 1, 1, 0]
                        + [1 - i for i in u[::-1]]
                    )
                    for Q in (1, 2, 5):
                        sw = {i: 1000 + i for i in range(1, h * Q + 1)}
                        construction((h, r, b, k), Q, raw, sw, 2**32)
                        count += 1
    require(count == 537, "scan count")
    print("strips", count)


def example(word, args, Q):
    h, _r, b, k = args
    raw = list(map(int, word))
    C0, m, contacts = data(raw)
    require(endpoints(raw, contacts) or Q == 1, "coverage")
    require(
        all(
            C0[1 - i] + C0[-1 - i] < 2 * C0[-i]
            for i in contacts
            if i > 0 and i - 1 in contacts and i + 1 in contacts
        )
        or Q == 1,
        "triple",
    )
    p = 2 * b + k + h
    H = b + h
    d = 2**60
    sw = {i: 1 for i in range(1, h * Q + 1)}
    if Q == 4:
        sw.update({2: 2**48, 3: 2**24})
    else:
        sw[1] = 2**48
    a, den, full, K, errors = construction(args, Q, raw, sw, d)
    L = len(a)
    _, old = values(a, sw, d)
    ties = {s for s, v in old.items() if v == m * Q * d * d}
    require(ties and max(ties) < -h * Q and max(old.values()) == m * Q * d * d, "short")
    z, count = values(a, full, den)
    target = m * Q * den**2
    keep = {s for s, v in count.items() if v == target}
    require(max(count.values()) <= target and keep <= ties, "combined")
    original, _, _ = data(a)
    kk = Counter()
    for i, x in K.items():
        for j, y in K.items():
            kk[i + j] += x * y
    for j in range((p + H) * Q, L - (p + H) * Q + 1):
        val = sum(v * original[-j - i] for i, v in kk.items())
        val -= sum(v * a[j + i] for i, v in errors[0].items())
        val -= sum(v * (1 - a[-j - 1 - i]) for i, v in errors[1].items())
        require(count[-j] == val, "overlap identity")
    start = sorted(keep)
    top = 0
    other = [den - x for x in z]
    for s in range(H * Q + 1, L):
        if not keep:
            break
        top = s - H * Q
        col = exchange(a, s)
        for j in list(keep):
            slope = corr(col, other, j) - corr(z, col, j)
            require(slope <= 0, "slope")
            if slope < 0:
                keep.remove(j)
    require(not keep, "survivors")
    require(
        (len(ties), start, top)
        == {
            52: (9, [], 0),
            58: (9, [], 0),
            62: (5, [], 0),
            216: (28, list(range(-53, -47)), 3),
        }[len(raw)],
        "stages",
    )
    print("word", args, len(raw), m, len(ties), start, top, flush=True)
    R = den * 2**16
    scale = den * R ** (2 * top)
    n = L // 2
    w = Counter({i: v * R ** (2 * top) for i, v in full.items()})
    for i in range(1, top + 1):
        w[H * Q + i] += scale // R ** (top + i)
    ordinary = {i: scale - n * w[i] for i in range(1, L)}
    require(min(ordinary.values()) >= 0, "signs")
    _, result = values(a, ordinary, n * scale)
    require(max(result.values()) < m * Q * (n * scale) ** 2, "peak")


if __name__ == "__main__":
    example(A, (1, 1, 5, 3), 4)
    example(B, (1, 1, 6, 3), 4)
    example(C, (1, 1, 6, 4), 4)
    l, u = rows(1, 1, 5, 3)
    base = "".join(12 * c for c in "110000011000111110")
    example(
        "".join(map(str, l)) + base[14:-14] + "".join(str(1 - i) for i in u[::-1]),
        (1, 1, 5, 3),
        1,
    )
    scan()
