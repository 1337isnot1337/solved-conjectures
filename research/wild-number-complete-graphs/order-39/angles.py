"""Integer Fourier evaluation of the marked pair kernel."""

from functools import cache
from math import comb as C
from math import factorial as F
from math import prod


@cache
def kraw(a, b):
    return tuple(
        sum((-1) ** j * C(b, j) * C(a, r - j) for j in range(max(0, r - a), min(b, r) + 1))
        for r in range(a + b + 1)
    )


@cache
def parts(n):
    return [
        (i, j, k, n - i - j - k)
        for i in range(n + 1)
        for j in range(n + 1 - i)
        for k in range(n + 1 - i - j)
    ]


def weight(h, n, v):  # X00, X01, X10, X11
    t = (n - h) // 3
    u = v[2] + v[3]
    w = v[1] + v[3]
    if u % 3 or w % 3:
        return 0
    val = 0
    for l in range(v[3] % 3, 4, 3):
        r = (h - 6 + l, 3 - l, 3 - l, l)
        if any(i < j for i, j in zip(v, r)):
            continue
        den = prod(F((i - j) // 3) for i, j in zip(v, r))
        val += (F(t) // den) * (h - 1) * (h * l - 9) * C(3, l) * C(h - 3, 3 - l) * prod(map(F, v))
    return val  # divide by n!*3*(h-3)*C(h,3)


def rot(pair, i):
    a, b = pair
    return ((a, b), (-b, a), (-a, -b), (b, -a))[i % 4]


def qstep(n, G, axis):
    """Apply the complex change of variables to rows or columns."""
    B = {}
    for i, j, k, l in parts(n):
        u, v, w, z = (i, k, j, l) if axis == 0 else (i, j, k, l)
        s = t = 0
        for r, a in enumerate(kraw(u, v)):
            if not a:
                continue
            for m, b in enumerate(kraw(w, z)):
                if not b:
                    continue
                q = (u + v - r, w + z - m, r, m) if axis == 0 else (u + v - r, r, w + z - m, m)
                x, y = rot(G[q], r + m)
                s += x * a * b
                t += y * a * b
        B[i, j, k, l] = s, t
    return B


@cache
def factor(d, a):
    # Angular polynomials in decreasing frequency
    b = d - a
    out = []
    for x, y in zip(kraw(b, a), kraw(a, b)):
        s, t = rot((x, 0), a)
        u, v = rot((y, 0), -b)
        out.append((s + u, t + v))
    return out


def convolve(f, g):
    s = [(0, 0)] * (len(f) + len(g) - 1)
    for i, (a, b) in enumerate(f):
        for j, (c, d) in enumerate(g):
            u, v = s[i + j]
            s[i + j] = (u + a * c - b * d, v + a * d + b * c)
    return s


def factors(d, k):
    a = factor(1, k & 1)
    k >>= 1
    for j in range(d):
        a = convolve(a, factor(3, k & 3))
        k >>= 2
    assert not k
    return a


SCALE = 10**14


def table(s):
    """The first index is the total length assigned singular mode one."""
    h, n = 9, 39
    N = n - 3 * s
    m = 1 + 3 * s
    G = {v: (weight(h, N, v), 0) for v in parts(N)}
    G = qstep(N, qstep(N, G, 0), 1)
    p = {}
    q = {}
    for (a, b, c, d), (x, y) in G.items():
        i = m - a - b + c + d
        j = m - a - c + b + d
        if min(i, j) < 0 or max(i, j) > 2 * m or i % 2 or j % 2:
            continue
        p[i // 2, j // 2, a + d] = x
        q[i // 2, j // 2, a + d] = y
    rows = [factors(s, k) for k in range(2 * 4**s)]
    norm = F(N) * 3 * (h - 3) * C(h, 3) * 2 ** (N + 2 * m)
    data = []
    for t in range(N + 1):
        w = kraw(N - t, t)
        P = [
            [sum(x * p.get((i, j, k), 0) for k, x in enumerate(w)) for j in range(m + 1)]
            for i in range(m + 1)
        ]
        Q = [
            [sum(x * q.get((i, j, k), 0) for k, x in enumerate(w)) for j in range(m + 1)]
            for i in range(m + 1)
        ]
        # bilinear over complex coefficients with real result
        for row in rows:
            real = [
                sum(x * P[i][j] - y * Q[i][j] for i, (x, y) in enumerate(row)) for j in range(m + 1)
            ]
            imag = [
                sum(y * P[i][j] + x * Q[i][j] for i, (x, y) in enumerate(row)) for j in range(m + 1)
            ]
            for col in rows:
                value = sum(x * a - y * b for (x, y), a, b in zip(col, real, imag, strict=True))
                assert sum(y * a + x * b for (x, y), a, b in zip(col, real, imag, strict=True)) == 0
                data.append(value)
    width = len(rows)

    def entry(t, i, j):
        return data[(t * width + i) * width + j]

    parity = [(i % 2 + (i // 2) % 4 + i // 8) % 2 for i in range(width)]
    for t in range(N + 1):
        for i in range(width):
            for j in range(width):
                v = entry(t, i, j)
                assert v == entry(t, j, i)
                if parity[i] == parity[j]:
                    assert v == entry(N - t, width - 1 - i, width - 1 - j)
                if s == 2:

                    def swap(k):
                        return k % 2 + 8 * ((k // 2) % 4) + 2 * (k // 8)

                    assert v == entry(t, swap(i), swap(j))
    scaled = [v * SCALE // norm if s == 1 else -((-v * SCALE) // norm) for v in data]
    assert max(map(abs, scaled)) < 41 * 10**8
    return scaled


def write_tables(stream):
    for s in range(3):
        print(*table(s), file=stream)
