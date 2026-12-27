"""Exact checks for delayed-correction.md. Python standard library only."""

import sys
from math import lcm
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from check_jump_layers import (
    Axy,
    F,
    build,
    check_implementation,
    columns,
    endpoint_counts,
    event_test,
    expansions,
    gradients,
    layer,
    moved_peak,
    obstruction,
    require,
    slopes,
)


def prepare(a):
    info = event_test(a)
    if info is None:
        return None
    m, K, J, _pairs, _, _A, R = info
    L = len(a)
    zero = dict.fromkeys(J, 0)
    v, _ = layer(L, J, 1, zero)
    scores = slopes(gradients(a, K), v)
    require(max(scores) <= 0, "weak")
    D = {k: min(abs(k - u) for u, w in zip(K, scores) if w < 0) for k in K}
    I = list(J)
    p = min(I[0], L - I[-1])
    stop = min(2 * p + 1, I[1], L - I[-2]) if len(I) >= 2 else 2 * p + 1
    return m, K, J, R, D, p, stop


def cells(L, J, s):
    return {x for i in J for x in range(max(0, i - s), min(L, i + s))}


def base(L, J, s, p):
    if s == 1 or s > p:
        return layer(L, J, s, dict.fromkeys(J, 0))[0]
    v = [0] * L
    for i, j in J.items():
        for c in (i - s + 1, i + s - 1):
            require(0 < c < L, "translated cut")
            v[c - 1] += j
            v[c] -= j
    return v


# Extreme cell values become cut weights, normalized at the two end jumps.
def carry(L, J, z, b, s):
    def at(i):
        return z[i] if 0 <= i < L else 0

    f = {i: j * at(i - b) for i, j in J.items()}
    g = {i: -j * at(i + b - 1) for i, j in J.items()}
    out = [0] * L
    for i, j in J.items():
        for c, w in ((i - s + 1, f[i] - f[min(J)]), (i + s - 1, g[i] - g[max(J)])):
            if 0 < c < L:
                out[c - 1] += j * w
                out[c] -= j * w
    return out


# Choose the right sides -1 on nearby marks, 0 farther inside.
def solve(a, info, b):
    _m, K, J, R, D, _p, _stop = info
    H = [k for k in K if D[k] >= b]
    L = len(a)
    S = sorted(cells(L, J, b))
    rows = gradients(a, H)
    if not H:
        return [0] * L
    _, [solution] = expansions(
        [[1] + [g[i] for g in rows] for i in S], [[0] + [-int(R[k] < b) for k in H]]
    )
    z = [0] * L
    for i, y in zip(S, solution):
        z[i] = y
    return z


def coefficients(a, info, b, z, fix):
    _m, K, J, R, D, p, stop = info
    require(2 <= b <= stop, "depth")
    L = len(a)
    V = columns(a) if fix else []
    H = [k for k in K if D[k] >= b]
    vals = dict(zip(H, slopes(gradients(a, H), z)))
    require(
        not sum(z) and all(t <= 0 and (t < 0 or R[k] >= b) for k, t in vals.items()),
        "correction",
    )
    require(
        all(not t or i in cells(L, J, b) for i, t in enumerate(z)), "correction support"
    )
    steps = {k: D[k] + 1 if D[k] < b else b if vals[k] < 0 else R[k] + 1 for k in K}
    U = []
    for s in range(1, max(steps.values()) + 1):
        x = base(L, J, s, p)
        y = [0] * L if s < b else z if s == b else carry(L, J, z, b, s)
        # Only change earlier cells after the correction depth has been reached.
        if fix and s >= b:
            keep = gradients(a, [k for k in K if steps[k] >= s])
            free = cells(L, J, s - 1)

            def obs(w, free=free, keep=keep):
                return [v for i, v in enumerate(w) if i not in free] + slopes(keep, w)

            _, sols = expansions(list(map(obs, V)), [obs(x), obs(y)])
            a1, a2 = [slopes(list(zip(*V)), u) for u in sols]
            require(obs(x) == obs(a1) and obs(y) == obs(a2), "representatives")
            x, y = a1, a2
        U.append((x, y))
    if fix:
        rank, _ = expansions(V, [w for uv in U for w in uv])
    else:
        rank = 0
    return U, steps, rank


def verify(a, K, steps, U):
    first = set()
    for v in U:
        require(not sum(v), "mass")
        for i, t in enumerate(v):
            if t and i not in first:
                require(t * (1 - 2 * a[i]) > 0, "box")
                first.add(i)
    leads = {}
    for k, g in zip(K, gradients(a, K)):
        for d in range(1, steps[k] + 1):
            c = slopes([g], U[d - 1])[0] - sum(
                Axy(U[i - 1], U[d - i - 1], abs(k)) for i in range(1, d)
            )
            if d < steps[k]:
                require(c == 0, ("vanish", k, d, c))
            else:
                require(c < 0, ("sign", k, d, c))
                leads[k] = c
    return leads


def earlier_obstruction():
    word = "111000111110100000000111"
    for factor in [1, 2, 3]:
        a = [int(c) for c in word for _ in range(factor)]
        _, K, J, R, D, _, _ = prepare(a)
        lags = [factor * k for k in (-4, 4, 8, 9, 10)]
        w = [2, 2, 1, 2, 1]
        require(
            all(k in K and D[k] >= factor for k in lags) and R[9 * factor] == 0,
            "dual support",
        )
        vals = slopes(list(zip(*gradients(a, lags))), w)
        require(
            all(vals[i] == 0 for i in cells(len(a), J, factor)),
            "flat on jump neighborhoods",
        )
    print("dual obstruction at depths 1, 2 and 3 on the three grids")


def ordinary(w, b, power, expected_rank, lag, degree, lead):
    a = list(map(int, w))
    info = prepare(a)
    m, K, _J, _R, _D, _p, _stop = info
    require(endpoint_counts(a, K) == (len(a) // 2,) * 2, "endpoint coverage")
    if len(a) == 20 and w in SIX:
        require(obstruction(event_test(a)[-2]), "earlier jump obstruction")
    z = solve(a, info, b)
    dirs, steps, rank = coefficients(a, info, b, z, True)
    U = build(dirs, F(1, 64), F(1, 4), F(1, 16))
    leads = verify(a, K, steps, U)
    x = [
        sum(v * F(1, 2 ** (s * power)) for s, v in enumerate(row, 1)) for row in zip(*U)
    ]
    den = lcm(*(v.denominator for v in x))
    delta = [int(v * den) for v in x]
    _, [coeff] = expansions(columns(a), [delta])
    peak, knots = moved_peak([den * t + v for t, v in zip(a, delta)], den)
    require(peak < F(2 * m, len(a)), "full peak")
    check_implementation(a, delta, coeff, den, peak, knots)
    require(
        (rank, knots, steps[lag], leads[lag]) == (expected_rank, [lag], degree, lead),
        "example details",
    )
    print(
        w,
        rank,
        "coverage",
        endpoint_counts(a, K),
        "peak",
        str(peak),
        knots,
        "leading",
        str(leads[knots[0]]),
        "degree",
        steps[knots[0]],
        "b",
        b,
        "q",
        power,
    )


SIX = [
    "11000000110011111010",
    "11000000011110101110",
    "11000000011101011110",
    "10100000110011111100",
    "10001010000111111100",
    "10000101000111111100",
]


def longer():
    # Exercise propagation across longer runs and layers with omitted transfers.
    word = "100000011111111011110010000001"
    for f in [2, 3, 4, 6, 9]:
        a = [int(c) for c in word for _ in range(f)]
        info = prepare(a)
        _, K, _J, _R, _D, _p, stop = info
        for b in (2, f + 1, stop):
            z = solve(a, info, b)
            dirs, steps, _ = coefficients(a, info, b, z, False)
            U = build(dirs, F(1, 2**65), F(1, 2**12), F(1, 2**24))
            verify(a, K, steps, U)
            require(max(steps.values()) == 2 * f + 1, "deepest degree")
            print(
                "repeat",
                f,
                "depth",
                b,
                "last degree",
                max(steps.values()),
                "nonzero carry",
                sum(bool(any(y)) for x, y in dirs[b:]),
            )


if __name__ == "__main__":
    earlier_obstruction()
    for i, w in enumerate(SIX):
        ordinary(
            w,
            2,
            8 if i % 3 == 0 else 4,
            19 if i % 3 == 0 else 18,
            (-8, -7, -6)[i % 3],
            2,
            F(-1, 1024),
        )
    ordinary("111000111110100000000111", 3, 4, 20, 9, 3, F(-11, 256))
    ordinary("10000001111011111000", 2, 4, 18, -8, 3, F(-5, 2048))
    ordinary("100000011111111011110010000001", 2, 4, 27, 9, 2, F(-1, 1024))
    longer()
