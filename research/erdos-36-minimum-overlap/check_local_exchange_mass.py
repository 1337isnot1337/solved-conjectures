"""Check the integral-norm exchange obstruction in Erdős #36 with exact integers."""

import itertools
import json
import sys
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

import check_real_exchange_cutoff as previous
from check_real_exchange_cutoff import A, D, H, I, K, N, P, U, exchange, require, slope

CAP = 26 * D + U
PHASE = (0, U, D // 2, D - U, D)
PIECES = [(a + b, b - a) for a, b in itertools.pairwise(PHASE)]
GRID = [j * D + h for j in range(9) for h in PHASE[:-1]] + [9 * D, CAP]
EDGES = [k for k in K if k + 1 in K]
MOVING = (1, 2, 6)
TOTAL = sum(P)


def full_rank_mod(rows):
    # A nonzero maximal minor modulo this prime is nonzero over the rationals.
    p = 1009
    mat = [[x % p for x in row] for row in rows]
    n = len(mat)
    r = 0
    for j in range(len(mat[0])):
        i = next((i for i in range(r, n) if mat[i][j]), None)
        if i is None:
            continue
        mat[r], mat[i] = mat[i], mat[r]
        inv = pow(mat[r][j], -1, p)
        for i in range(r + 1, n):
            mult = mat[i][j] * inv
            mat[i] = [(x - mult * y) % p for x, y in zip(mat[i], mat[r], strict=True)]
        r += 1
        if r == n:
            return True
    return False


def strip_checks():
    # Integer arithmetic on a grid of 16 subcells per native cell. The
    # integrated quadratic on [0,1/4] is an exact trapezoidal sum.
    count = 0
    for n in range(1, 5):
        for red in itertools.combinations(range(2 * n), n):
            a = [int(i in red) for i in range(2 * n)]
            aa = [x for x in a for _ in range(16)]
            one = exchange(a, 1)
            w1, w2 = exchange(aa, 1), exchange(aa, 2)
            mix = [x + 2 * y for x, y in zip(w1, w2, strict=True)]
            for k in range(1 - 2 * n, 2 * n):
                g = slope(a, k, one)
                for sign in (-1, 1):
                    area = 0
                    for u in range(5):
                        lag = 16 * k + sign * u
                        require(
                            slope(aa, lag, mix)
                            == g * (max(1 - u, 0) + 2 * max(2 - u, 0)),
                            "jump formula",
                        )
                        area += (1 if u in (0, 4) else 2) * previous.corr(mix, mix, lag)
                    require(area == 0, "one-sided cancellation")
                    count += 1
    print("Oriented jump checks", count)


def check_face():
    previous.check_word()
    previous.dual()
    previous.primal()
    v = [exchange(A, j) for j in range(28)]
    sig = [1 - 2 * x for x in A]
    require(full_rank_mod([*v[1:], sig]), "distance columns and complement")
    require(
        full_rank_mod([[slope(A, k, w) for k in I] for w in v[1:10]]),
        "nine independent columns",
    )
    require(all(k in EDGES or k - 1 in EDGES for k in I), "nonisolated support")
    g = [slope(A, k, v[1]) for k in I]
    require(
        g == [1, 0, -16, 0, -1, -2, 0, 0, 1, 0]
        and sum(p * x for p, x in zip(P, g, strict=True)) == 0,
        "short slopes",
    )
    for k in I:
        require(
            sum(h * slope(A, k, w) for h, w in zip(H, v[1:10], strict=True))
            + (D - U) * slope(A, k, v[26])
            + U * slope(A, k, v[27])
            == 0,
            "critical null vector",
        )
    require(all(k in I and k in EDGES for k in MOVING), "moving lag choices")
    require(D % 2 == 0 and 0 < 2 * U < D, "ordered phases")
    require(len(GRID) == 38 and len(EDGES) == 21, "grid sizes")


def load_data():
    data = json.loads(Path(__file__).with_name("local-exchange-mass.json").read_text())
    scale = data["scale"]
    moving = data["moving"]
    require(type(scale) is int and scale > 0, "scale")
    require(
        len(moving) == 3 and all(type(x) is int and x >= 0 for x in moving),
        "moving multipliers",
    )
    rows = []
    for row in data["fixed"]:
        v = [0] * (9 + 3 * len(EDGES))
        for j, x in row:
            require(type(j) is int and 0 <= j < len(v) and v[j] == 0, "column index")
            require(type(x) is int and (j < 9 or x >= 0), "fixed multiplier sign")
            v[j] = x
        rows.append(v)
    require(len(rows) == len(GRID) and not any(rows[0]), "fixed multiplier rows")
    return scale, moving, rows


def sampled(t):
    # The subcell midpoints r and cell index i below represent i+r/(2D).
    def entry(i, r):
        return sum(
            A[j] - A[i]
            for j in (i + (r + 2 * t) // (2 * D), i + (r - 2 * t) // (2 * D))
            if 0 <= j < N
        )

    return [[entry(i, r) for i in range(N)] for r, _ in PIECES]


def linear(w, k):
    # D times the variation at the lag k/D.
    def component(i, r):
        j = i + (r + 2 * k) // (2 * D)
        l = i + (r - 2 * k) // (2 * D)
        return (1 - A[j] if 0 <= j < N else 0) - (A[l] if 0 <= l < N else 0)

    return sum(
        width * sum(x * component(i, r) for i, x in enumerate(row))
        for (r, width), row in zip(PIECES, w, strict=True)
    )


def features(w, t):
    eq = [max(0, D - abs(t - j * D)) - h * (t == CAP) for j, h in enumerate(H, 1)]
    return eq + [linear(w, k * D + d) for k in EDGES for d in PHASE[1:-1]]


def cross(w, v):
    # D times the sum of the two unnormalized weighted correlations.
    return sum(
        width
        * p
        * sum(x[i] * y[i + k] + y[i] * x[i + k] for i in range(N) if 0 <= i + k < N)
        for (_, width), x, y in zip(PIECES, w, v, strict=True)
        for k, p in zip(I, P, strict=True)
    )


def certificate():
    scale, moving, rows = load_data()
    W = [sampled(t) for t in GRID]
    X = [features(w, t) for w, t in zip(W, GRID, strict=True)]
    L = len(GRID)

    def fixed(i, j):
        return sum(a * b for a, b in zip(rows[i], X[j], strict=True))

    def vary(i, j):
        t = GRID[i]
        h = 0 if t == CAP else min(t % D, (-t) % D)
        return sum(
            m * (linear(W[j], k * D + h) - linear(W[j], k * D))
            for m, k in zip(moving, MOVING, strict=True)
        )

    # Multiply both sides by 2000 * scale * sum(P) * D^2.
    def z(i, j):
        return TOTAL * (
            1000 * D * (fixed(i, j) + fixed(j, i))
            - 2 * scale * min(D, GRID[i]) * min(D, GRID[j])
        )

    def y(i, j):
        return (
            1000 * D * (scale * cross(W[i], W[j]) - TOTAL * (vary(i, j) + vary(j, i)))
        )

    yy = [[0] * L for _ in GRID]
    zz = [[0] * L for _ in GRID]
    count = 0
    for i in range(L):
        for j in range(i + 1):
            yy[i][j] = yy[j][i] = y(i, j)
            zz[i][j] = zz[j][i] = z(i, j)
            require(zz[i][j] >= yy[i][j], f"corner {i} {j}")
            count += 1
    middle = 0
    for i in range(L - 2):
        for j in range(i + 1):
            if i % 4 == j % 4:
                a, b = j, j + 1
            elif i % 4 + j % 4 == 3:
                a, b = j + 1, j
            else:
                continue
            require(
                zz[i][b] + zz[i + 1][a] >= yy[i][a] + yy[i + 1][b], f"diagonal {i} {j}"
            )
            middle += 1
    require((count, middle) == (741, 342), "all cells covered")
    print(
        "Corners", count, "diagonal coefficients", middle, "margin", Fraction(1, 1000)
    )


if __name__ == "__main__":
    strip_checks()
    check_face()
    certificate()
