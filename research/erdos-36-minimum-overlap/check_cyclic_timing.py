"""Exact checks of cyclic-timing.md on the original grids."""

import sys
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import lcm
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from check_cell_transfers import check_implementation, expansions, gradients, slopes
from check_cyclic_propagation import (
    columns,
    corr,
    endpoint_counts,
    exchange,
    leading,
    require,
    slope,
)
from check_end_depths import data, moved_peak


def setup(a):
    L = len(a)
    _, _, m, P, N = data(a)
    K = sorted(P + [-j for j in N])
    v = [a[j] - a[-1 - j] for j in range(L)]
    g = [1 + x for x in v]
    h = [1 - x for x in v]

    def deficit(k, s):
        b = [1 - x for x in a]
        return 2 * m - corr(a, b, k + s) - corr(a, b, k - s)

    r = {}
    for k in K:
        d = 0
        while (
            k - d - 1 in K
            and k + d + 1 in K
            and (k < 0 or h[k - d - 1] == h[k + d] == 0)
        ):
            d += 1
        r[k] = d
    if any(g[j] for j in N if r[-j]):
        return None
    tight = any(2 * deficit(-j, 1) == g[j] for j in N if not r[-j])
    turn = any(h[j - 1] == 0 < h[j] and j - 1 in K and j + 1 in K for j in P)
    if tight and turn:
        return None
    return m, K, h, g, r, deficit, tight, turn


def directions(a, info, fix=False):
    L = len(a)
    _m, K, _h, g, R, _d, tight, _turn = info
    W = [
        2 * x + 3 * y if not tight else 4 * x + 3 * y
        for x, y in zip(exchange(a, 1), exchange(a, L - 1))
    ]
    path = {7: W} if not tight else {max(R.values()) + 2: W}
    missing = []
    free = {i for i, v in enumerate(W) if v}
    for s in range(2, max(R.values()) + 2):
        V = exchange(a, s)
        Z = exchange(a, L - s)
        U = [x + y for x, y in zip(V, Z)]
        r = s - 1
        if tight:
            if not g[r] and any(k < 0 and R[k] == r and not slope(a, k, U) for k in K):
                missing.append(s)
                z = [0] * L
                z[r] = 1
                z[L - 1 - r] = -1
                if fix:
                    rows = gradients(a, [k for k in K if R[k] >= r])

                    def obs(w, rows=rows, free=free):
                        return [v for i, v in enumerate(w) if i not in free] + slopes(
                            rows, w
                        )

                    _, [co] = expansions(list(map(obs, columns(a))), [obs(z)])
                    v = slopes(list(zip(*columns(a))), co)
                    require(obs(v) == obs(z), "repair")
                    z = v
            else:
                z = [-t for t in Z]
            path[s + max(R.values()) + 1] = [4 * x + y for x, y in zip(U, z)]
            free.update(i for i, t in enumerate(U) if t)
        else:
            path[4 * s + 5] = U
    return path, missing


def inspect(a, info, path):
    _m, K, h, _g, R, d, tight, _turn = info
    moved = set()
    for v in path.values():
        require(sum(v) == 0, "mass")
        for i, x in enumerate(v):
            if x and i not in moved:
                require((1 - 2 * a[i]) * x > 0, "inward")
                moved.add(i)
    for k in K:
        r = R[k]
        if tight:
            first = leading(a, path, k)
            require(
                first[0] == r + 2 + max(R.values()) and first[1] < 0,
                ("slope", k, r, first),
            )
        else:
            predicted = 7 if not r else 4 * r + 9
            if k > 0 and r > 0 and d(k, r + 1) == h[k - r - 1] == 0:
                predicted = 14 if r == 1 else 4 * r + 12
            q, y = leading(a, path, k)
            require(q == predicted and y < 0, ("degree", k, r, predicted, q, y))


FIRST = "101000110000001111111110010100"
SECOND = "10000110001001111111001010"
THIRD = "10000100011110110111101000"


def example(w, f, t, lag, rank, expected):
    a = [int(i) for i in w for _ in range(f)]
    L = len(a)
    m, K, _h, _g, R, _d, tight, turn = info = setup(a)
    require(
        endpoint_counts(a, K) == (L // 2, L // 2) and m * 4 < L,
        "coverage and nontrivial ratio",
    )
    require(
        any(slope(a, k, exchange(a, 1)) > 0 for k in K) == (w != SECOND),
        "sign of one-cell slopes",
    )
    path, missing = directions(a, info, True)
    inspect(a, info, path)
    delta = [sum(v[i] * F(1, t**q) for q, v in path.items()) for i in range(L)]
    den = lcm(*(v.denominator for v in delta))
    delta = [int(v * den) for v in delta]
    peak, knots = moved_peak([den * x + y for x, y in zip(a, delta)], den)
    require(
        peak < F(2 * m, L) and knots == [lag] and leading(a, path, lag) == expected,
        "full peak and leading change",
    )
    if tight:
        actual, [coeff] = expansions(columns(a), [delta])
        require(actual == rank, "rank")
        if missing:
            require(w == SECOND and missing == [2], "exceptional repair")
            from check_cell_transfers import signatures

            sig = signatures(columns(a))
            require(sig[1] != sig[-2], "direct transfer is outside span")
        else:
            require(w == THIRD, "no transfer")
    else:
        require(turn and not missing, "turn")
        old = {
            1: [5 * x + 6 * y for x, y in zip(exchange(a, 1), exchange(a, L - 1))],
            **{2 * s + 2: path[4 * s + 5] for s in range(2, max(R.values()) + 1)},
        }
        require(
            leading(a, old, -14 * f + 1) == (2, 5)
            and leading(a, path, -14 * f + 1) == (13, -1),
            "earlier path",
        )
        if f == 5:
            require(leading(a, path, 33) == (20, -1), "product before next slope")
        coeff = [0] * (L - 1)
        coeff[0] = 2 * t ** (max(path) - 7)
        coeff[-1] = 3 * t ** (max(path) - 7)
        for s in range(2, max(R.values()) + 2):
            for i in (s, L - s):
                coeff[i - 1] += t ** (max(path) - 4 * s - 5)
        scale = F(den, t ** max(path))
        coeff = [x * scale for x in coeff]
        require(
            min(coeff) >= 0 and slopes(list(zip(*columns(a))), coeff) == delta,
            "nonnegative distance weights",
        )
    if tight:
        check_implementation(a, delta, coeff, den, peak, knots)
    print(w, "copies", f, "t inverse", t, "degree", expected[0], "peak lags", knots)


def sample():
    count = Counter()
    for n in range(1, 11):
        for red in combinations(range(1, 2 * n - 1), n - 1):
            a = [int(i == 0 or i in red) for i in range(2 * n)]
            info = setup(a)
            count["words"] += 1
            if not info:
                continue
            _m, _K, h, g, R, d, tight, turn = info
            path, missing = directions(a, info)
            inspect(a, info, path)
            count["second" if tight else "first"] += 1
            if missing:
                count["transfer"] += 1
                solved, _ = directions(a, info, True)
                inspect(a, info, solved)
            if turn:
                count["turn"] += 1
            if not tight and any(
                k < 0 and r and d(k, r + 1) <= g[-k - r] + g[-k + r]
                for k, r in R.items()
            ):
                count["new"] += 1
            if not tight and any(
                k > 0 and r and d(k, r + 1) == h[k - r - 1] == 0 for k, r in R.items()
            ):
                count["product"] += 1
    require(
        count
        == {
            "words": 66197,
            "first": 65320,
            "turn": 1420,
            "second": 178,
            "new": 42,
            "product": 16,
            "transfer": 4,
        },
        "sample totals",
    )
    print(count)


if __name__ == "__main__":
    for f, t, lag, degree, y in [
        (1, 4, -12, 17, -1),
        (2, 2, -23, 29, -3),
        (3, 2, -35, 37, -1),
        (5, 2, -58, 57, -1),
    ]:
        example(FIRST, f, t, lag, None, (degree, y))
    example(SECOND, 1, 8, -12, 24, (4, -2))
    example(THIRD, 1, 4, -9, 24, (3, -2))
    sample()
