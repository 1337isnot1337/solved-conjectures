"""Integer replay of the cumulative-reflection correction and four-moment cutoff."""

import json
import sys
from fractions import Fraction as Q
from itertools import pairwise
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from check_central_intervals import (
    SCALE,
    C,
    N,
    X,
    check_vector,
    cosine_basis,
    interpolate,
    lower_bound,
    require,
)
from check_ordered_halves import ALL_BANDS

# The even response is rounded down to this denominator.
U = 10**10
LAST = 588


def cutoff(basis):
    """Certify the overlap bound beyond 1.175 by a four-cosine polynomial."""
    require(N == 3000 and C == 3 * 10**9, "mesh for tail masses")
    coeff = {3: -613, 6: -346, 9: -106, 15: 8}
    moment = sum(max(v * b for b in ALL_BANDS[j - 1]) for j, v in coeff.items())
    require(moment == -850545, "tail polynomial moment")

    def value(i, j):
        # Use the trace of the indicator on interval i at both of its ends.
        h = int(i < 525)
        p = sum(v * basis[j][j0 - 1] for j0, v in coeff.items())
        err = abs(p + C * (1000 * h - 365))
        ramp = abs(510 * (1 - h) - min(510, max(0, j - 360)))
        return max(510 * err, 1000 * C * ramp)

    num = sum(value(i, i) + value(i, i + 1) for i in range(N))
    trap = Q(num, 4 * N * 510 * 1000 * C)
    curv = Q(247 * sum(j * j * abs(v) for j, v in coeff.items()), 2400 * N * N * 1000)
    err = Q(sum(map(abs, coeff.values())), 1000 * C)
    base = Q(33, 80) + Q(moment, 10**7) + trap + curv + err
    require(base + Q(282, 34000) < Q(38004, 100000), "tail cutoff")
    require(Q(17, 50) * (Q(3806, 10000) - base) > Q(301, 100000), "local area")
    print("Bound before the local term", base)


def check_identity():
    """Integrate (10) over each lag cell for every antisymmetric basis vector."""
    checks = 0
    for n in range(1, 25):
        weights = [(7 * i * i + 3 * n * i + 2 * n + 1) % 17 - 8 for i in range(n)] + [0]
        # Cell means of Z scaled by 6n.
        left = []
        area = 0
        for a, b in pairwise(weights):
            left.append(area + 2 * a + b)
            area += 3 * (a + b)
        z = left + left[::-1] + [0] * (2 * n + 1)

        def slope(t, n=n, weights=weights):
            if 0 <= t < 6 * n:
                j = t // 6
                return weights[j] - weights[j + 1]
            return 0

        for j in range(2 * n):
            triangles = []
            for cell in range(n):
                for dx, dy in ((1, 3), (3, 1), (5, 3), (3, 5)):
                    x, y = 6 * j + dx, 6 * cell + dy
                    q = abs(6 * n - x)
                    value = (
                        slope(6 * n + x - y) + slope(q + y) + slope(q - y)
                        if j < n
                        else slope(y - q)
                    )
                    triangles.append((y, value))
            for i in range(n):
                other = 2 * n - 1 - i
                diff = z[i + j + 1] - z[i + j] - z[other + j + 1] + z[other + j]
                p = sum(i < k <= other for k in (j, j + 1))
                # Average in x, integrate in y, multiply by 24n. The values of
                # 6n Q at the four triangle centroids are the clipped integers.
                total = sum(max(0, min(6, 6 * (n - i) - y)) * t for y, t in triangles)
                require(
                    total == 4 * diff + 12 * weights[0] * p, "integrated derivative"
                )
                checks += 1
    print("Integrated derivative identities", checks)


def even_bounds(basis):
    """Reuse the three original even functions, including their interpolation errors."""
    data = json.loads((HERE / "ordered-halves.json").read_text())
    out = []
    for obj, size in zip(data, (40, 50, 50), strict=True):
        g, err = interpolate(obj, size)
        out.append(
            [
                ((lower_bound(g, basis, i, obj["q"][i], ALL_BANDS) - err) * U) // 1
                for i in range(LAST + 1)
            ]
        )
    return list(zip(*out, strict=True))


def derivative(slopes, i, j):
    """Largest piecewise derivative in a coarse open square. Units of SCALE."""
    m = len(slopes)

    def slope(a):
        return slopes[a // 6] if 0 <= a < 6 * m else 0

    def triangle(dx, dy):
        x, y = 6 * i + dx, 6 * j + dy
        q = abs(6 * m - x)
        if x < 6 * m:
            return slope(6 * m + x - y) + slope(q + y) + slope(q - y)
        return slope(y - q)

    return max(triangle(dx, dy) for dx, dy in ((1, 2), (5, 2), (3, 1), (3, 5)))


def case(obj, even):
    lo, hi = obj["lo"], obj["hi"]
    nodes = obj["w"]
    m = len(nodes) - 1
    check_vector(nodes, m + 1)
    require(0 < m <= X and X % m == 0 and nodes[-1] == 0, "weight mesh")
    step = X // m
    params = obj["parameters"]
    count = (X - lo + step - 1) // step
    require(len(params) in (2, count + 1), "area bins")
    for row in params:
        check_vector(row, 5)
        require(row[0] <= SCALE and min(row[2:]) >= 0, "coefficient signs")
    # s is minus the slope. W is represented in units of SCALE * U.
    slopes = [m * (a - b) for a, b in pairwise(nodes)]
    area = [0]
    for a, b in pairwise(nodes):
        for j in range(step):
            area.append(
                area[-1]
                + (2 * step * a + (2 * j + 1) * (b - a)) * (U // (2 * step * X))
            )
    rem = max(map(abs, slopes)) * (U // (8 * X * X))
    worst = None
    for h in range((LAST + step - 1) // step):
        prices = [derivative(slopes, h, y) for y in range(count)]
        if len(params) == 2:
            prices = [max(prices)]
        prices.append(0)  # the unused area budget
        for i in range(h * step, min(LAST, (h + 1) * step) + 1):
            r = min(i, 2 * X - i)
            for (theta, beta, e1, e2, e3), price in zip(params, prices, strict=True):
                # -delta + beta*(2*delta-x) is affine in delta.
                delta = 238800 if 2 * beta >= SCALE else 238286
                total = (2 * beta - SCALE) * delta * (U // 10**6) - beta * i * (U // X)
                total += max(0, beta - nodes[0]) * 751 * (U // 10000)
                total += 282 * price * (U // 100000) + rem
                f1, f2, f3 = even[i]
                total -= e1 * f1 + e2 * f2 + e3 * f3
                pos = (SCALE if r >= lo else theta) * U - area[r]
                if r <= hi and (i <= X or hi > 2 * X - LAST):
                    pos = max(pos, area[r] - theta * U)
                score = total + pos
                if worst is None or score > worst[0]:
                    worst = (score, i)
    top, index = worst
    print(
        f"[{lo},{hi}] / 500: upper {-((-top * 10**8) // (SCALE * U))} / 10^8 at node {index}"
    )
    require(top * 100000 < -4 * SCALE * U, "not strict enough")
    return top


def main():
    require(X == 500 and SCALE == 10**8 and len(ALL_BANDS) == 24, "scales")
    basis = cosine_basis(24)
    cutoff(basis)
    check_identity()
    even = even_bounds(basis)
    data = json.loads((HERE / "cumulative-reflections.json").read_text())
    start = 0
    for obj in data:
        lo, hi = obj["lo"], obj["hi"]
        check_vector([lo, hi], 2)
        require(lo == start and lo < hi <= X, "interval cover")
        case(obj, even)
        start = hi
    require(start == X, "last interval")


if __name__ == "__main__":
    main()
