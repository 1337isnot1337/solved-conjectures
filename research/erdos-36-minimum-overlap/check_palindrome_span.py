"""Exact tests for palindrome-span.md. Python 3.12, standard library only."""

import sys
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_run_propagation import (
    add,
    counts,
    exchange,
    odd,
    pairs,
    require,
    slopes,
    solve,
    transport,
    words,
)


def columns(a, sign):
    size = len(a)
    return [
        [
            (a[i + s] - v if i + s < size else 0)
            + sign * (a[i - s] - v if i >= s else 0)
            for i, v in enumerate(a)
        ]
        for s in range(1, size)
    ]


def coefficient(a, x, t):
    # [z^t](AX-WY) using the literal products.
    size = len(a)
    return sum(
        (a[t - i] - a[i]) * x[i] for i in range(max(0, t - size + 1), min(size, t + 1))
    )


def root(a, sign):
    # For L=4p, sign +1 tests Phi_p and sign -1 tests Phi_{2p}.
    # Reduce A(sign*z) modulo z^p-1 and compare with a multiple of W_p.
    p = len(a) // 4
    return (
        len({sum(sign**i * a[i] for i in range(j, len(a), p)) for j in range(p)}) == 1
    )


def all_triples():
    # Complementation lets us take the first cell red.
    total = adverse = paired = 0
    for n in range(2, 11):
        size = 2 * n
        for tail in words(size - 1, n - 1):
            a = [1] + tail
            c = counts(a)
            m = max(c.values())
            contacts = [k for k in c if c[k] == m]
            linked = [k for k in contacts if m in (c[k - 1], c[k + 1])]
            centers = [k for k in linked if c[k - 1] == c[k + 1] == m]
            if len({abs(k) for k in centers}) != 1 or len(linked) != 3 * len(centers):
                continue
            j = abs(centers[0])
            require(
                set(linked) == {k + h for k in centers for h in (-1, 0, 1)},
                "triple selection",
            )
            total += 1
            paired += len(centers) == 2
            v = exchange(a, 1)
            if a[-1] == 0 and centers == [j]:
                v = add(v, exchange(a, size - 1))
            w = exchange(a, j)
            alpha = min(-slopes(a, w, k) for k in centers)
            require(alpha > 0, "diagonal")
            if max(slopes(a, v, k) for k in centers) > 0:
                adverse += 1
                require(
                    a[-1] == 1
                    and all(
                        slopes(a, w, k) < 2 * alpha for k in linked if k not in centers
                    ),
                    "run ends",
                )
                x = add(v, [4 * t for t in w], 4 * alpha - 1)
            else:
                x = add(v, w, 4 * m + 1)
            require(max(slopes(a, x, k) for k in contacts) < 0, "strict slopes")
            q = 4 * size * (1 + max(map(abs, x))) ** 2
            y = add(a, x, q)
            require(min(y) >= 0 and max(y) <= q and sum(y) == n * q, "box and mass")
            peak = max(sum(y[i] * (q - y[i + k]) for i in pairs(size, k)) for k in c)
            require(peak < m * q * q, ("peak", a))
    print("all triples, paired, adverse", total, paired, adverse)


def contact_bounds(a):
    n = len(a) // 2
    c = counts(a)
    m = max(c.values())
    K = [j for j in c if j > 0 and c[j] == m]
    D = {j: list(map(abs, exchange(a, j))) for j in K}
    H = {j: [int(i >= j) + int(i + j < 2 * n) for i in range(2 * n)] for j in K}
    for j in K:
        v = exchange(a, j)
        require(sum(D[j]) == 4 * m, "unlike endpoints")
        if j < n:
            r = D[j].count(2)
            require(slopes(a, v, j) == c[2 * j] - 2 * m - r, "diagonal")
        for k in K:
            twice = 2 * slopes(a, v, k)
            require(
                twice
                == sum(
                    d * (h - 2 * f) for d, h, f in zip(D[j], H[k], D[k], strict=True)
                ),
                "slope count",
            )
            correction = sum(h * f for h, f in zip(H[j], D[k], strict=True))
            require(
                twice + correction <= 4 * (c.get(j + k, 0) + c[k - j]), "cross bound"
            )
            if j < n and twice == 4 * m:
                require(not any(D[k][j : 2 * n - j]), "boundary support")
    return K


def triple():
    half = "1101111110011111010000010010000100"
    a = list(map(int, half + half[::-1]))
    size = len(a)
    K = contact_bounds(a)
    require(K == [4, 15, 16, 17, 21, 34] and counts(a)[16] == 15, "triple contacts")
    covered = {
        j for k in K for i in pairs(size, k) if a[i] != a[i + k] for j in (i, i + k)
    }
    require(len(covered) == size, "triple coverage")
    v, w = exchange(a, 1), exchange(a, 16)
    require([slopes(a, v, k) for k in K] == [-10, -4, 1, -7, -4, -18], "unit slopes")
    require([slopes(a, w, k) for k in K] == [6, -3, -23, -8, -12, -24], "center slopes")
    y = add(a, add(v, w), 8)
    require(min(y) >= 0 and max(y) <= 8 and sum(y) == 4 * size, "triple box")
    score = {k: sum(y[i] * (8 - y[i + k]) for i in pairs(size, k)) for k in counts(a)}
    peak = max(score.values())
    require(
        peak == 956 < 15 * 64 and {k for k in score if score[k] == peak} == {-4, 4},
        "triple peak",
    )
    print("triple, peak numerator / denominator", peak, 64)


def check_small():
    tested = eligible = 0
    for p in (1, 2, 3, 4, 5):
        n = 2 * p
        for left in words(n, p):
            a = left + left[::-1]
            tested += 1
            contact_bounds(a)
            e = len(a) - 1
            theorem = p in (3, 5) and any(a[i] == a[i + n] for i in range(n))
            eligible += theorem
            for sign in (1, -1):
                cols = columns(a, sign)
                for j in range(n):
                    x = [0] * len(a)
                    x[j] = 1
                    x[e - j] = sign
                    coeff = [coefficient(a, x, t) for t in range(2 * e + 1)]
                    require(
                        coeff[e] == 0 and coeff == [sign * t for t in coeff[::-1]],
                        "reversal",
                    )
                    for s, col in enumerate(cols, 1):
                        require(
                            col[j] + sign * col[e - j] == 2 * coeff[e - s],
                            (a, sign, j, s),
                        )
                if theorem:
                    _, rank = solve(cols, [0] * len(a))
                    if sign == 1:
                        require(rank == n - 1, ("even", a))
                    else:
                        require(n - int(root(a, 1)) <= rank <= n, ("odd", a))
    print("palindromes, prime cases without complementary halves", tested, eligible)


def example(half, sign, h, scale, K, adverse, initial, final, numerator, lag):
    a = list(map(int, half + half[::-1]))
    size = len(a)
    n = size // 2
    require(size == 68 and sum(a) == n, half)
    c = counts(a)
    m = max(c.values())
    require(contact_bounds(a) == K, "positive lags")
    require(
        m == 16 and {k for k in c if c[k] == m} == set(K + [-j for j in K]), "contacts"
    )
    require(
        {
            j
            for k in c
            if c[k] == m
            for i in pairs(size, k)
            if a[i] and not a[i + k]
            for j in (i, i + k)
        }
        == set(range(size)),
        "coverage",
    )
    cols = columns(a, 1)
    v = exchange(a, 1)
    require(cols[0] == v and slopes(a, v, adverse) == 1 and adverse in K, "unit")
    require(slopes(a, [1 - 2 * z for z in a], K[0]) > 0, "uniform")
    d = add(v, [-y for y in odd(a)], h)
    x = add(d, transport(a, d), scale)
    for vector, target in ((d, initial), (x, final)):
        require(sum(vector) == 0 and vector == vector[::-1], "balance and symmetry")
        require(
            all(
                (1 - 2 * u) * y >= int(w != 0)
                for u, y, w in zip(a, vector, v, strict=True)
            ),
            "box direction",
        )
        require([slopes(a, vector, j) for j in K] == target, "slopes")
        require(not root(vector, sign), "missing cyclic direction")
    require(max(initial) == 0 and max(final) < 0, "propagation")
    cyclic = [add(cols[s - 1], cols[-s]) for s in range(1, n + 1)]
    require(root(a, sign) and all(root(u, sign) for u in cyclic), "root")
    coeff, rank = solve(cols, x)
    _, odd_rank = solve(columns(a, -1), [0] * size)
    _, cyclic_rank = solve(cyclic, [0] * size)
    require(
        rank == n - 1 and odd_rank >= n - int(sign == 1) and cyclic_rank < rank, "ranks"
    )
    denominator = 256
    weights = [Fraction(1, n) - z / denominator for z in coeff]
    require(min(weights) >= 0, "ordinary weights")
    result = a
    for col, w in zip(cols, weights, strict=True):
        result = add(col, result, w)
    y = [denominator * (1 - u) - z for u, z in zip(a, x, strict=True)]
    require([denominator * t for t in result] == y, "ordinary exchange replay")
    require(
        0 <= min(y) and max(y) <= denominator and sum(y) == denominator * n,
        "mass and box",
    )
    r = {k: sum(y[i] * (denominator - y[i + k]) for i in pairs(size, k)) for k in c}
    require(max(r.values()) == numerator < m * denominator**2, "peak")
    require({k for k in r if r[k] == numerator} == {-lag, lag}, "final lags")
    print(
        "order, cyclic / ordinary / odd ranks, peak, positive lag",
        17 if sign == 1 else 34,
        cyclic_rank,
        rank,
        odd_rank,
        numerator,
        denominator**2,
        lag,
    )


if __name__ == "__main__":
    all_triples()
    check_small()
    triple()
    example(
        "1101100011110011010111110010000000",
        1,
        3,
        3,
        [2, 8, 10, 13, 14, 15, 16, 17],
        16,
        [-27, -17, -32, -10, -1, 0, -1, -18],
        [-119, -41, -46, -30, -13, -2, -21, -34],
        1047966,
        15,
    )
    example(
        "1100110111101011110000100001000101",
        -1,
        2,
        4,
        [1, 2, 3, 4, 6, 11, 13],
        2,
        [-48, -4, 0, -10, -28, -7, -7],
        [-96, -64, -14, -16, -69, -18, -22],
        1044918,
        3,
    )
