"""Exact tests for jump-layers.md. Uses only the Python standard library."""

import sys
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import lcm
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from check_cell_transfers import (
    check_implementation,
    columns,
    expansions,
    gradients,
    slopes,
)
from check_end_depths import data, endpoint_counts, moved_peak
from check_plateau_exchanges import require
from check_reflected_turns import marked


def event_test(a):
    L = len(a)
    _, _, m, P, N = data(a)
    K = sorted(P + [-i for i in N])
    J = {i: a[i] - a[i - 1] for i in range(1, L) if a[i] != a[i - 1]}
    pairs = {j: [(i, i + j) for i in J if i + j in J] for j in {abs(k) for k in K}}
    active = set()
    Z = set()
    if a[0] != 1:
        raise ValueError("orient red first")
    for k in K:
        j = abs(k)
        T = sum(J[i] * J[u] for i, u in pairs[j])
        if T > 0:
            return None
        cuts = ([j] if k > 0 else []) + ([L - j] if (k > 0) != bool(a[-1]) else [])
        hits = [i for i in cuts if i in J]
        if not T and k - 1 in K and k + 1 in K:
            if hits:
                return None
            if pairs[j]:
                Z.add(j)
        if hits or pairs[j]:
            active.add(k)
    R = {k: 0 for k in K}
    for k in K:
        while k - R[k] not in active and k + R[k] not in active:
            R[k] += 1
            require(k - R[k] in K and k + R[k] in K, "exit")
    A = [[J[t] * (J.get(t + j, 0) + J.get(t - j, 0)) for t in J] for j in sorted(Z)]
    return m, K, J, pairs, sorted(Z), A, R


def layer(L, J, s, w):
    # coefficient of the constant and linear part
    lo = min(J)
    hi = max(J)
    alpha = 0 if lo >= s else lo
    beta = L if hi <= L - s else hi
    x, y = [0] * L, [0] * L
    for i, z in J.items():
        shifts = (
            [(i, 1, w[i])]
            if s == 1
            else [
                (i - s + 1, i - alpha, w[i] - w[lo]),
                (i + s - 1, beta - i, w[i] - w[hi]),
            ]
        )
        for c, b, d in shifts:
            if 0 < c < L:
                require(b > 0, "affine weight")
                for v, t in [(x, b), (y, d)]:
                    v[c - 1] += z * t
                    v[c] -= z * t
    return x, y


def add(x, y, c=1):
    return [v + c * w for v, w in zip(x, y)]


def combine(a, J, rows, R, w, fix):
    L = len(a)
    V = columns(a) if fix else []
    x, y = layer(L, J, 1, w)
    require(not fix or x == V[0], "V1")
    dirs = [(x, y)]
    M = {i for i, t in enumerate(x) if t}
    for s in range(2, max(R.values()) + 2):
        x, y = layer(L, J, s, w)
        # Any earlier cells are free. Corrections preserve new cells and surviving slopes.
        if fix:
            # project the two components onto S preserving outside M and slopes
            keep = [g for k, g in zip(R, rows) if R[k] >= s - 1]

            def obs(z, keep=keep):
                return [t for i, t in enumerate(z) if i not in M] + slopes(keep, z)

            _, sol = expansions(list(map(obs, V)), [obs(x), obs(y)])
            x, y = (slopes(list(zip(*V)), t) for t in sol)
            require(
                [obs(x), obs(y)] == list(map(obs, layer(L, J, s, w))),
                "slope and support repair",
            )
        dirs.append((x, y))
        M.update(i for i, t in enumerate(x) if t)
    return dirs


def Axy(a, b, k):
    return sum(a[i] * b[i + k] for i in range(len(a) - k))


def build(dirs, e, d, z):
    return [
        add(x, y, e**3) if s == 1 else [e * d ** (s - 2) * v for v in add(x, y, z)]
        for s, (x, y) in enumerate(dirs, 1)
    ]


def leads(a, K, R, U):
    # exact leading coefficients of the changes
    first = {}
    for s, v in enumerate(U, 1):
        for i, t in enumerate(v):
            if t and i not in first:
                if (1 - 2 * a[i]) * t <= 0:
                    return None
                first[i] = s
    out = {}
    for k, row in zip(K, gradients(a, K)):
        for h in range(R[k] + 1):
            x = slopes([row], U[h])[0]
            x -= sum(Axy(U[i], U[h - 1 - i], abs(k)) for i in range(h))
            if h < R[k]:
                require(not x, "earlier lag")
        if x >= 0:
            return None
        out[k] = x
    return out


def obstruction(A):
    for i, j, k in combinations(A, 3):
        if all(x + 2 * y + z == 0 for x, y, z in zip(i, j, k)):
            return True
    return False


def sample():
    count = Counter()
    total = 0
    for n in range(1, 11):
        for red in combinations(range(1, 2 * n), n - 1):
            a = [int(i == 0 or i in red) for i in range(2 * n)]
            total += 1
            info = event_test(a)
            if not info:
                continue
            _, K, J, _, Z, A, R = info
            count["local", a[-1]] += 1
            if A:
                try:
                    _, [w] = expansions(list(zip(*A)), [[-1] * len(A)])
                except ValueError:
                    require(obstruction(A), "uncertified failure")
                    count["blocked"] += 1
                    continue
                require(slopes(A, w) == [-1] * len(A), "jump inequalities")
            else:
                w = [0] * len(J)
            w = dict(zip(J, w))
            count["passed", a[-1]] += 1
            if not Z and max(R.values()) < 1:
                x, _ = layer(len(a), J, 1, w)
                require(max(slopes(gradients(a, K), x)) < 0, "one-cell slopes")
                continue
            ds = combine(a, J, gradients(a, K), R, w, False)
            B = 1 + int(max(abs(v) for v in w.values()))
            U = build(ds, F(1, (n * B + 4) ** 4), F(1, 16 * n), F(1, (16 * n * B) ** 2))
            require(leads(a, K, R, U), "sample leading signs")
            count[1 + max(R.values())] += 1
    require(
        total == 125476
        and count
        == {
            ("local", 1): 56515,
            ("local", 0): 62058,
            ("passed", 1): 56515,
            ("passed", 0): 62052,
            "blocked": 6,
            1: 2595,
            2: 878,
            3: 18,
        },
        "sample totals",
    )
    print(total, "words through twenty cells", count)


def examples():
    samples = [
        (
            "100011111010010001",
            [0, 1, F(-3, 14), F(-11, 7), 1, F(11, 14), 0, 1],
            15,
            4,
            8,
        ),
        ("10000001111011111000", [0, -1, -3, 0, 0], 18, 4, -8),
        (
            "100000011111111011110010000001",
            [0, 1, F(-1532, 657), F(838, 657), F(1495, 657), F(1495, 657), 0, 1],
            27,
            25,
            11,
        ),
    ]
    for word, wt, srank, p, target in samples:
        a = list(map(int, word))
        L = len(a)
        m, K, J, pairs, Z, A, R = event_test(a)
        require(max(slopes(A, wt)) < 0 and len(J) == len(wt), "jump weights")
        require(endpoint_counts(a, K) == (L // 2, L // 2), "endpoint coverage")
        if L == 18:
            require(
                any(len(marked(a, K, s)) == 2 for s in (1, -1)), "both reflected turns"
            )
        else:
            require(
                R[target] == 2
                and any(i < 2 or L - h < 2 for i, h in pairs[abs(target) - 2]),
                "clipped pair",
            )
        dirs = combine(a, J, gradients(a, K), R, dict(zip(J, wt)), True)
        rank, _ = expansions(columns(a), [v for d in dirs for v in d])
        require(rank == srank, "distance span")
        U = build(dirs, F(1, 64), F(1, 4), F(1, 16))
        q = leads(a, K, R, U)
        require(q and R[target] == max(R.values()), "example leading signs")
        x = [sum(v * F(1, 2 ** (s * p)) for s, v in enumerate(r, 1)) for r in zip(*U)]
        t = lcm(*(v.denominator for v in x))
        change = [int(t * v) for v in x]
        _, [coeff] = expansions(columns(a), [change])
        peak, knots = moved_peak([t * b + v for b, v in zip(a, change)], t)
        require(peak < F(2 * m, L) and knots == [target], "strict full peak")
        check_implementation(a, change, coeff, t, peak, knots)
        print(
            word,
            "jumps",
            list(J),
            "tested",
            Z,
            "leading",
            q[target],
            "peak",
            peak,
            "at",
            knots,
        )
    a = list(map(int, "111000111110100000000111"))
    _, K, _, _, Z, A, _ = event_test(a)
    require(
        endpoint_counts(a, K) == (12, 12)
        and set(Z) >= {8, 9, 10}
        and obstruction([A[Z.index(j)] for j in (8, 9, 10)]),
        "boundary of the test",
    )
    print("positive dependence at 8, 9, 10")


if __name__ == "__main__":
    examples()
    sample()
