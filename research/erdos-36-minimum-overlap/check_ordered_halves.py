"""Rational check for arbitrary gaps between mirror disagreements of one orientation."""

import json
import sys
from fractions import Fraction as Q
from itertools import pairwise
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_central_intervals import (
    BANDS,
    LAST,
    SCALE,
    TARGET,
    X,
    check_vector,
    cosine_basis,
    interpolate,
    lower_bound,
    require,
)

# Complete the 24 intervals from Theorem 1.2 in Ercan v1.
ALL_BANDS = BANDS + (
    (-962, 1501),
    (-982, 777),
    (-1620, 791),
    (-1553, 875),
    (-1420, 861),
)
W = 50
T = 2 * X
CASES = ((0, 36, 40), (36, 39, 50), (39, 50, 50))


def kernel(mesh, beta, x, y, unit):
    """At a jump, take the larger limit."""
    q = abs(unit - x)
    if x <= unit:
        z = mesh[unit + x - y] - mesh[q + y]
        if y < q:
            return z + mesh[q - y]
        if y == q:
            return z + max(mesh[0], beta)
        return z + beta
    if y < q:
        return 0
    if y == q:
        return max(0, beta - mesh[0])
    return beta - mesh[y - q]


def kernel_max(mesh, beta, x, ymax, price):
    """Nonnegative upper bound on K(x,y)-price*y at vertices, scaled by T*SCALE."""
    value = 0
    for y in range(x % 2, ymax + 1, 2):
        value = max(value, kernel(mesh, beta, x, y, T) - price * y)
    return value


def check_formula():
    """Integrate K on each cell rectangle for w(t)=2-2t, beta=2."""
    count = 0
    for n in range(1, 25):
        unit = 6 * n
        mesh = [2 * max(unit - i, 0) for i in range(3 * unit + 1)]
        # Cell averages of W(min(t,2-t)) scaled by 3n^2.
        left = [3 * n * (2 * i + 1) - (3 * i * i + 3 * i + 1) for i in range(n)]
        z = left + left[::-1] + [0] * (2 * n + 1)
        for i in range(n):
            mirror = 2 * n - i - 1
            for j in range(2 * n):
                diff = z[i + j + 1] - z[i + j] - z[mirror + j + 1] + z[mirror + j]
                prefix = sum(i < k <= mirror for k in (j, j + 1))
                # Each affine triangle has integral given by its centroid.
                total = sum(
                    kernel(mesh, 2 * unit, 6 * j + dx, 6 * (n - 1 - i) + dy, unit)
                    for dx, dy in ((1, 3), (3, 5), (5, 3), (3, 1))
                )
                require(total == 8 * diff + 24 * n * prefix, "integrated mirror kernel")
                count += 1
    print("Checked", count, "integrated kernel identities")


def verify(data, basis, lo, hi, segments):
    check_vector([data["a"], data["b"], data["m"], data["p"]], 4)
    require((data["a"], data["b"]) == (lo, hi), "range")
    beta, theta = data["m"], data["p"]
    require(beta >= 0 and 0 <= theta <= SCALE, "multipliers")
    nodes = data["w"]
    check_vector(nodes, W)
    check_vector(data["y"], LAST)
    require(min(data["y"]) >= 0, "moment prices")
    require(X % W == 0 and X == 500 and LAST == 610, "grid")
    g, err_g = interpolate(data, segments)
    pieces = list(pairwise(nodes + [0]))
    err_w = Q(W * max(abs(b - a) for a, b in pieces), 8 * X * X * SCALE)
    step = T // W
    mesh = [W * (a * (step - k) + b * k) for a, b in pieces for k in range(step)]
    mesh.extend([0] * (2 * T + 1))
    area = [0]
    for i in range(X):
        area.append(area[-1] + mesh[2 * i] + mesh[2 * i + 2])
    cost = [Q(0)] * (LAST + 1)
    for j, price in enumerate(data["y"]):
        # On each shift strip, it suffices to test corners and centers.
        z = max(
            kernel_max(mesh, beta * T, x, (W - lo) * step, price)
            for x in (2 * j, 2 * j + 1, 2 * j + 2)
        )
        extra = Q(282 * price * T + 6960 * z, 100000 * SCALE * T)
        for i in (j, j + 1):
            cost[i] = max(cost[i], extra)

    results = []
    for i, row in enumerate(data["q"]):
        r = min(i, 2 * X - i)
        tail = Q(theta, SCALE) - Q(area[r], T * T * SCALE)
        signed = tail
        if lo * X <= W * i <= W * X:
            signed += 1 - Q(theta, SCALE)
        # For alpha <= .78, a negative shift with x>1 needs x>=1.22.
        if r * W <= hi * X and (i <= X or hi * X > W * (2 * X - LAST)):
            signed = max(signed, -tail)
        uniform = Q(beta, SCALE) * (Q(4771, 10000) - Q(i, X))
        value = signed + uniform + cost[i] - lower_bound(g, basis, i, row, ALL_BANDS)
        results.append(value + err_w + err_g)
    worst = max(results)
    print(
        f"[{lo}/{W}, {hi}/{W}]: node {results.index(worst)}/{X}, "
        f"upper bound {-((-worst * 10**9) // 1)}/10^9"
    )
    require(worst < TARGET, "insufficient margin")


def main():
    check_formula()
    tests = json.loads(Path(__file__).with_name("ordered-halves.json").read_text())
    basis = cosine_basis(len(ALL_BANDS))
    for data, case in zip(tests, CASES, strict=True):
        verify(data, basis, *case)


if __name__ == "__main__":
    main()
