"""Exact checks for the successive linear tests for Erdős #36."""

import sys
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from check_adjacent_contacts import dot, midpoint_row, odd_column
from check_cell_transfers import (
    check_implementation,
    columns,
    expansions,
    gradients,
    slopes,
)
from check_end_depths import data, dilate, endpoint_counts
from check_plateau_exchanges import require
from check_shift_distribution import direction

A = list(map(int, "1111101000010000001010001111111100"))
R = (4, 6, 15, 17, 18, 19, 28, 30)
T = (4, 15, 18, 19)
K = (-15, -13, -12, -11, -10, -8, 3, 4, 5, 6, 8)
SIG = [1 - 2 * c for c in A]
Z = (-12, -10, -8, 3, 4, 6)


def signed(vals):
    vec = [0] * len(A)
    for i, v in zip(R, vals, strict=True):
        vec[i] = SIG[i] * v
    require(sum(vec) == 0, "balance")
    return vec


def dual(weights, offset):
    # Coefficients on inward amounts after adding a multiple of the balance row.
    rows = gradients(A, weights)
    return [
        SIG[i] * (offset + dot([row[i] for row in rows], weights.values())) for i in R
    ]


def edges(lag, support):
    return [(i, j) for i, j in combinations(support, 2) if j - i == abs(lag)]


def verify_rounds():
    _, _, m, plus, minus = data(A)
    require(m == 8 and tuple(sorted([-k for k in minus] + plus)) == K, "contacts")
    require(endpoint_counts(A, K) == (17, 17), "endpoint coverage")
    first = signed([1, 0, 1, 0, 1, 1, 0, 0])
    second = signed([9, 1, 4, 13, 3, 1, 1, 4])
    odd = [odd_column(A, j) for j in range(1, len(A))]
    u = [0] * len(A)
    u[15], u[19] = -1, 1
    require(expansions(columns(A), [first, second])[0] == 33, "even span")
    require(expansions(odd, [u])[0] == 33, "odd span")
    require([i for i, x in enumerate(first) if x] == list(T), "first support")
    rows = gradients(A, K)
    slopes0 = slopes(rows, first)
    require(slopes0 == [-1, -1, 0, -1, 0, 0, 0, 0, -2, 0, -1], "first slopes")
    require(
        tuple(k for k, b in zip(K, slopes0, strict=True) if b == 0) == Z, "zero slopes"
    )
    require(
        [k for k in Z if k + 1 in Z] == [3] and dot(midpoint_row(A, 3), u) == -2,
        "interval",
    )
    require(
        dual(dict(zip(Z, (2, 1, 2, 1, 3, 2), strict=True)), -2)
        == [0, 4, 0, 1, 0, 0, 1, 5],
        "forced zeros",
    )
    same = [k for k in Z if any(A[i] == A[j] for i, j in edges(k, T))]
    require(same == [4], "first quadratic removal")
    remaining = [k for k in Z if k not in same]
    require(
        slopes(gradients(A, remaining), second) == [-1, 0, -1, -1, -1], "second slopes"
    )
    require(slopes(gradients(A, [4]), second) == [15], "returning cost")
    require(
        edges(-10, T) == [] and edges(-10, R) == [(18, 28)] and A[18] == A[28],
        "last pair",
    )
    require(all(rows[K.index(-10)][i] == 0 for i in R), "invariant lag")
    return second


def check_native_barrier():
    require(dual({4: 1, 6: 1}, -1) == [0, 1, 0, 0, 0, 0, 1, 3], "first identity")
    require(
        dual({4: 1, 6: 1, -12: 3, -8: 3, 3: 3}, -1) == [0, 4, 0, 0, 0, 0, 1, 0],
        "second identity",
    )
    require(dual({3: 1}, 0) == [0, 0, 0, 0, -1, 1, 1, 0], "third identity")
    table = {
        4: [(15, 19, 1)],
        6: [],
        -12: [(6, 18, 1), (18, 30, 1)],
        -8: [],
        3: [(15, 18, -1)],
    }
    for k, want in table.items():
        require(
            [(i, j, SIG[i] * SIG[j]) for i, j in edges(k, R)] == want, "native products"
        )


def thirds(second):
    fine = dilate(A, 3)
    w = [0] * len(fine)
    for i, values in zip(
        T, ([-1, -2, 0], [1, 2, 0], [0, 0, -3], [2, 0, 1]), strict=True
    ):
        w[3 * i : 3 * i + 3] = values
    v = dilate(second, 3)
    _, _, m, plus, minus = data(fine)
    knots = sorted([-j for j in minus] + plus)
    require(m == 24, "thirds peak")
    for k, b in zip(knots, slopes(gradients(fine, knots), w), strict=True):
        if k % 3:
            require(b < 0, "strict interior")

    def corr(j):
        return F(dot(w[: -3 * j], w[3 * j :]), 3)

    require(
        corr(4) == F(2, 3) and all(corr(abs(k)) == 0 for k in Z if k != 4),
        "thirds products",
    )
    outer = [F(x + y, 6) for x, y in zip(w[::3], w[2::3], strict=True)]
    mid = [F(x, 3) for x in w[1::3]]
    odd = [F(y - x, 6) for x, y in zip(w[::3], w[2::3], strict=True)]
    expansions(columns(A), [outer, mid])
    expansions([odd_column(A, j) for j in range(1, len(A))], [odd])
    mean = [(2 * x + y) / 3 for x, y in zip(outer, mid, strict=True)]
    require(mean == [F(x, 3) for x in signed([1, 0, 1, 0, 1, 1, 0, 0])], "even mean")
    require(
        all(
            0 <= SIG[i] * x <= 1
            for i in range(len(A))
            for x in (outer[i] - odd[i], outer[i] + odd[i], mid[i])
        ),
        "pair box",
    )
    require(F(2, 3) * dot(midpoint_row(A, 3), odd) == F(-2, 9), "odd mean")

    def auto(vector, j):
        return dot(vector[:-j], vector[j:])

    for k in K:
        j = abs(k)
        require(
            2 * (auto(outer, j) + auto(odd, j)) + auto(mid, j) == corr(j) / 3,
            "paired quadratics",
        )
    rank, (u, z) = expansions(columns(fine), [w, v])
    require(rank == 99, "thirds distance rank")
    h = 8192
    change = [i * h * h + j for i, j in zip(w, v, strict=True)]
    coeff = [i * h * h + j for i, j in zip(u, z, strict=True)]
    reduction = F(h * h + 3, 17 * h**6)
    check_implementation(fine, change, coeff, h**3, F(8, 17) - reduction, [-30])
    print("Normalized improvement", reduction)


def reserve_test():
    checks = 0
    for n in range(1, 5):
        for red in combinations(range(2 * n), n):
            word = [int(i in red) for i in range(2 * n)]
            for q in range(1, 7):
                fine = dilate(word, q)
                for t in range(q):
                    cols = [direction(fine, q * j + t) for j in range(2 * n)]
                    require(
                        [sum(z) for z in zip(*cols, strict=True)]
                        == [n * (1 - 2 * x) for x in fine],
                        "offset reserve",
                    )
                    checks += 1
    print("Separate offset checks", checks)


if __name__ == "__main__":
    v = verify_rounds()
    check_native_barrier()
    thirds(v)
    reserve_test()
