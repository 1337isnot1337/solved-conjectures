"""Exact checks for the two projections and reflection argument in Erdős #36."""

from collections import Counter
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_translated_edges import (
    cyclic,
    counts,
    dot,
    exchange,
    odd,
    pairs,
    require,
    slopes,
    solve,
)


def projection(a, Z, U):
    L = len(a)
    e = L - 1
    T = exchange(a, e)
    unmarked = sorted(k for k in Z if not slopes(a, T, k))
    edges = sorted(k for k in Z if k + 1 in Z)
    m = max(counts(a).values())
    D = odd(a, 1)
    V = exchange(a, 1)
    # 2X = (L+1)V + (2i-e)D + 2LT at opposite ends.
    d = [(L + 1) * V[i] + (2 * i - e) * D[i] + 2 * L * T[i] for i in range(L)]
    y = [
        (4 * i - 2 * e) * V[i] + (2 * e + 1) * z - 4 * e * D[i]
        for i, z in enumerate(odd(a, e))
    ]
    require(
        sum(d) == 0 and all(slopes(a, d, k) == -4 * m for k in unmarked),
        "constant native slope",
    )

    def H(x, k):
        def P(j):
            return sum(x[i] * (1 - a[i + j]) + a[i] * x[i + j] for i in pairs(L, j))

        return P(k + 1) - P(k)

    for k in edges:
        mark = k not in unmarked or k + 1 not in unmarked
        require(H(y, k) < 0 if mark else H(y, k) == 0, "odd signs")
    stats = []
    for op, rhs in [(exchange, d), (odd, y)]:

        def observe(x):
            off = [t for t, u in zip(x, U, strict=True) if not u]
            if op is exchange:
                return off + [slopes(a, x, k) for k in unmarked]
            return off + [H(x, k) for k in edges]

        require(all(u or not t for t, u in zip(rhs, U, strict=True)), "target support")
        cols = [op(a, s) for s in range(1, L)]
        target = observe(rhs)
        rank, co = solve([observe(x) for x in cols], target)
        require(co is not None, "span failure")
        fitted = [dot(row, co) for row in zip(*cols)]
        require(observe(fitted) == target, "exact projection")
        stats.append(len(target) - rank)

    # Can a single native change impose a common negative slope even at marks?
    def native(x):
        return [t for t, u in zip(x, U, strict=True) if not u] + [
            slopes(a, x, k) for k in sorted(Z)
        ]

    cols = [exchange(a, s) for s in range(1, L)]
    target = [0] * U.count(0) + [-1] * len(Z)
    rank, co = solve([native(x) for x in cols], target)
    require(co is not None, "native span failure")
    x = [dot(row, co) for row in zip(*cols)]
    require(native(x) == target, "native fit")
    # Add enough U to make the change inward and strictly decrease every maximum.
    C = counts(a)
    c = 1 + max([abs(v) for v in x] + [abs(slopes(a, x, k)) for k in C if C[k] == m])
    x = [v + c * u for v, u in zip(x, U, strict=True)]
    require(
        sum(x) == 0 and all((1 - 2 * b) * v >= 0 for b, v in zip(a, x, strict=True)),
        "inward",
    )
    require(all(slopes(a, x, k) < 0 for k in C if C[k] == m), "strict descent")
    return tuple(stats) + (len(target) - rank,)


def run(lines):
    cases = Counter()
    coverage = Counter()
    bylength = Counter()
    for line in lines:
        w = line.split()[0]
        a = list(map(int, w))
        L = len(a)
        require(a[0] == 1 and a[-1] == 0 and sum(a) * 2 == L, "balanced opposite ends")
        C = counts(a)
        m = max(C.values())
        K = {k for k in C if C[k] == m}
        U = cyclic(a, 1)
        require(all(slopes(a, U, k) <= 0 for k in K), "weakness")
        Z = {k for k in K if not slopes(a, U, k)}
        require(
            any(
                k < 0
                and k + 1 in K
                and k + 2 in K
                and a[-k] == 1
                and a[L - 1 + k] == 0
                and C.get(k - 1, 0) == m - 1
                for k in K
            ),
            "outer triple",
        )
        require(
            any(k > 0 and slopes(a, exchange(a, L - 1), k) < 0 for k in Z),
            "positive mark",
        )
        endpoints = {
            t
            for k in K
            for i in pairs(L, k)
            if a[i] and not a[i + k]
            for t in (i, i + k)
        }
        stats = projection(a, Z, U)
        cases[stats] += 1
        bylength[L] += 1
        coverage[len(endpoints) == L] += 1
    print("Exact fits by even/odd/native row corank", cases)
    print("Lengths", bylength)
    print("All cells covered", coverage)


def check_reflection():
    for w in [
        "11001000111011110000111111011111110010110000000100000011110000100011101100",
        "101001011010",
        "110100001000111011110100",
    ]:
        a = list(map(int, w))
        L = len(a)
        require(all(x != y for x, y in zip(a, reversed(a), strict=True)), "reflection")
        C = counts(a)
        m = max(C.values())
        K = sorted(k for k in C if C[k] == m)
        U = cyclic(a, 1)
        require(max(slopes(a, U, k) for k in K) <= 0 or 4 * m >= L, "test hypotheses")
        for op, sgn in [(exchange, -1), (odd, 1)]:
            for q in range(L - 1):
                col = op(a, L - 1 - q)
                require([sgn * x for x in col] == col[::-1], "column reflection")
                coeff = [1 - a[i] - a[q - i] if i <= q else 0 for i in range(L)]
                require(
                    [x + sgn * y for x, y in zip(coeff, coeff[::-1], strict=True)]
                    == col,
                    "coefficient identity",
                )
        if 4 * m >= L:
            z = [1 - 2 * x for x in a]
            for k in K:
                slope = slopes(a, z, k)
                ac = sum(z[i] * z[i + k] for i in pairs(L, k))
                require(slope < 0 or slope == 0 and ac == abs(k), "uniform")
            continue
        require(
            L == 74 and m == 18 and K == [-7, -6, -4, 2, 3, 4, 5, 6, 22, 36],
            "prime case",
        )
        Z = {k for k in K if not slopes(a, U, k)}
        X = [
            (i + 1) * (a[i + 1] if i < L - 1 else 0)
            + (L - i) * (a[i - 1] if i else 0)
            - (L + 1) * a[i]
            + L * (i == L - 1)
            for i in range(L)
        ]
        require(
            X == [-z for z in X[::-1]] and sum(X) == 0, "antisymmetric native change"
        )
        require(
            all(
                slopes(a, X, k) == -2 * m
                for k in Z
                if not slopes(a, exchange(a, L - 1), k)
            ),
            "native slopes",
        )
        # A nonzero determinant modulo 1009 suffices over the rationals.
        for op in (exchange, odd):
            basis = {}
            for s in range(1, L):
                v = op(a, s)[: L // 2]
                for i in range(L // 2):
                    if not v[i] % 1009:
                        continue
                    if i not in basis:
                        inv = pow(v[i], -1, 1009)
                        basis[i] = [(x * inv) % 1009 for x in v]
                        break
                    v = [
                        (x - v[i] * y) % 1009 for x, y in zip(v, basis[i], strict=True)
                    ]
            require(len(basis) == L // 2, "prime example rank")
    print(
        "Reflected word of length 74, ranks 37 and 37. Uniform and coefficient checks passed."
    )


if __name__ == "__main__":
    check_reflection()
    run(
        """110100001000111011110100
10100001001111101111001000
11101100001000001101111010
1110000000011011011110111000
1110001000010010011111111000
1001000111111100001101010100
1001010111000000111101110100
1100001111110100100010101100
1001011111001110100000011100
1100101011101101000000111100
1010000111110110010001110010
1011000111011001000001111010
1100011111101000110000010110
1101000100001111110001010110
1101010100111100000001110110
1000111101101110010000001110
1000111111011000100100001110
100010001011010111101111100000
100001001111111111000010101000
110000001001111011011110101000
110000010001101101011111101000
101000011011111110010001011000
100000011111110111100001100100
100010000101111111000111100100
100001111111011100000110010100
100001001111101111100001010100
100001111111011000011001010100
100101001111101110100000011100
111010000001010010011101111100
111010100001001000011011111100
100101000001110111011111000010
101000000110111101100111100010
100011110011011110110000001010
111001011101100000001001111010
101110000110010000100111111010
100000101111011111100010000110
110001111110100010000011010110
101111000001000100011111010110
101011111100100001001100001110
111110000010000101001011101110
110110000111000000010111101110
110101100111110001000000011110
110101011001111001000000011110
111010101111000000000011011110
110101011110000010000011011110
100111101110000001000010111110
110110011110000100000001111110""".splitlines()
    )
