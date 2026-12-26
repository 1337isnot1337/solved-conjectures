"""Exact upper bounds on two combinations of interval masses in Erdős #36."""

import json
from fractions import Fraction as Q
from itertools import combinations, pairwise
from math import factorial
from operator import mul
from pathlib import Path

# Ercan, 2612.07534v1, Theorem 1.2, rows l=1,...,19 in frequency order.
BANDS = (
    (839, 896),
    (1889, 1995),
    (1207, 1296),
    (-396, -142),
    (-529, -240),
    (579, 764),
    (753, 1007),
    (-243, 5),
    (-776, -489),
    (-157, 263),
    (588, 878),
    (45, 879),
    (-800, 421),
    (-723, 701),
    (-824, 928),
    (-905, 780),
    (-1625, 937),
    (-669, 803),
    (-740, 992),
)
SCALE = 10**8
C = 3 * 10**9
N = 3000
X = 500
LAST = 610
TARGET = Q(23825, 100000)


def require(ok, label):
    if not ok:
        raise ValueError(label)


def arctan_bounds(d):
    partial = sum(Q((-1) ** k, (2 * k + 1) * d ** (2 * k + 1)) for k in range(14))
    return partial, partial + Q(1, 29 * d**29)


def cosine_basis(terms):
    lo, hi = arctan_bounds(5)
    ll, hh = arctan_bounds(239)
    pi = Q(3141592653589793, 10**15)
    upper = pi + Q(1, 10**15)
    require(pi < 16 * lo - 4 * hh < 16 * hi - 4 * ll < upper, "Machin bounds")
    require((upper / 2) ** 2 < Q(247, 100), "curvature")
    require(
        (upper - pi) / 2 + (upper / 2) ** 22 / factorial(22) < Q(1, C), "cosine error"
    )
    # Horner evaluation at i*pi/(2*N) with a common integer denominator.
    a, b = pi.numerator, 2 * N * pi.denominator
    coeff = [
        (-1) ** k * (factorial(20) // factorial(2 * k)) * b ** (20 - 2 * k)
        for k in range(11)
    ]
    quarter = []
    for i in range(N + 1):
        value = 0
        for r in reversed(coeff):
            value = value * (i * a) ** 2 + r
        quarter.append((C * value) // coeff[0])

    def cosine(i):
        k = i % (4 * N)
        k = min(k, 4 * N - k)
        return quarter[k] if k <= N else -quarter[2 * N - k]

    return [tuple(cosine(i * l) for l in range(1, terms + 1)) for i in range(N + 1)]


def check_vector(row, size):
    require(
        type(row) is list and len(row) == size and all(type(v) is int for v in row),
        "integer vector",
    )


def lower_bound(g, basis, j, row, bands=BANDS):
    check_vector(row, len(bands) + 1)
    q = row[1:]
    moment = sum(min(c * a, c * b) for c, (a, b) in zip(q, bands, strict=True))
    offset = j * (N // X)
    trapezoid = 0
    for i, values in enumerate(basis):
        y = g[i + offset] + g[abs(i - offset)] - C * row[0]
        residual = abs(y - sum(map(mul, values, q)))
        trapezoid += residual if i in (0, N) else 2 * residual
    curvature = sum(l * l * abs(c) for l, c in enumerate(q, 1))
    return (
        Q(moment, 10000 * SCALE)
        - Q(trapezoid, 4 * N * C * SCALE)
        - Q(sum(map(abs, q)), C * SCALE)
        - Q(247 * curvature, 2400 * N * N * SCALE)
    )


def interpolate(data, n):
    nodes = data["g"]
    check_vector(nodes, n)
    require(nodes[0] + 2 * sum(nodes[1:]) == 0, "balance")
    require(N % n == N % X == C % N == 0, "meshes")
    segments = list(pairwise(nodes + [0]))
    slopes = [0] + [n * (b - a) for a, b in segments] + [0]
    variation = 2 * sum(abs(b - a) for a, b in pairwise(slopes))
    shift_error = Q(variation, 16 * X * X * SCALE)
    step = N // n
    g = [
        (a * (step - t) + b * t) * (C // step) for a, b in segments for t in range(step)
    ]
    g.extend([0] * (LAST * (N // X) + 1))
    require(type(data["q"]) is list and len(data["q"]) == LAST + 1, "shift grid")
    return g, shift_error


def verify(data, basis, n, short, radius):
    g, shift_error = interpolate(data, n)
    check_vector([data["m"], data["p"]], 2)
    beta, lam = Q(data["m"], SCALE), Q(data["p"], SCALE)
    require(beta >= 0 and 0 <= lam <= 1 and (n != 60 or lam == 0), "multipliers")
    bounds = []
    for j, row in enumerate(data["q"]):
        h = int(j <= short)
        k = int(450 <= j <= 500)
        penalty = h + lam * (k - h) + beta * (Q(4771, 10000) + radius * h - Q(j, X))
        bounds.append(penalty - lower_bound(g, basis, j, row) + shift_error)
    top = max(bounds)
    require(top < TARGET, f"failed at {bounds.index(top)} / {X}")
    print(
        f"{n} segments: worst node {bounds.index(top)}/{X}, "
        f"upper bound {-((-top * 10**9) // 1)}/10^9, including shift interpolation"
    )


def check_identities():
    """Independent integral for g(t) = 1-2|t| on the board, zero outside."""
    rows = 0
    for n in range(1, 7):
        # 6n^2 times the cell average of the primitive t(1-|t|).
        pos = [3 * n * (2 * i + 1) - 2 * (3 * i * i + 3 * i + 1) for i in range(n)]
        primitive = [-x for x in reversed(pos)] + pos

        def integrals(s, n=n):
            # Evaluate the primitive at u/(2n) in units of 1/(4n^2).
            def at(u):
                return u * max(0, 2 * n - abs(u))

            return [
                sum(at(2 * i + 2 + d) - at(2 * i + d) for d in (s, -s))
                for i in range(n)
            ]

        # The cell integrals are quadratic between integer shift knots.
        simpson = []
        for j in range(2 * n):
            samples = [integrals(2 * j + i) for i in range(3)]
            simpson.append([a + 4 * b + c for a, b, c in zip(*samples, strict=True)])
        for red in combinations(range(2 * n), n):
            a = [int(i in red) for i in range(2 * n)]
            v = [x - y for x, y in zip(a, reversed(a), strict=True)]
            twice_f = [a[n + i] + a[n - i - 1] - 1 for i in range(n)]

            def entry(vec, i, size=2 * n):
                return vec[i] if 0 <= i < size else 0

            b = [1 - x for x in a]
            for k in range(-2 * n, 2 * n):
                j, eps = (k, 1) if k >= 0 else (-1 - k, -1)
                row = [
                    entry(b, i + k + 1)
                    - entry(b, i + k)
                    + entry(a, i - k - 1)
                    - entry(a, i - k)
                    for i in range(2 * n)
                ]
                lhs = sum(map(mul, row, primitive))
                require(4 * lhs == sum(map(mul, twice_f, simpson[j])), "primitive")
                for t in range(n):
                    rhs = (
                        entry(v, t - 1 - j)
                        + entry(v, t + j)
                        - eps * (t <= j < 2 * n - t)
                    )
                    require(sum(row[t : 2 * n - t]) == rhs, "symmetric interval")
                rows += 1
    print(f"Checked {rows} signed intervals through twelve cells")


def main():
    check_identities()
    first, second = json.loads(
        Path(__file__).with_name("central-intervals.json").read_text()
    )
    basis = cosine_basis(len(BANDS))
    verify(first, basis, 60, 17, Q(34, 1000))
    verify(second, basis, 40, 35, Q(696, 10000))


if __name__ == "__main__":
    main()
