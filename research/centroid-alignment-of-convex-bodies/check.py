#!/usr/bin/env python3
"""Numerical checks for PROOF.md. They illustrate the statements and prove nothing.

Needs numpy and scipy. Runs in less than a minute.
"""
import itertools
import math

import numpy as np
from scipy.optimize import linprog
from scipy.spatial import ConvexHull, HalfspaceIntersection

rng = np.random.default_rng(3556)


def centroid(points):
    """Centroid of the convex hull of the points."""
    hull = ConvexHull(points)
    origin = points.mean(axis=0)
    simplices = points[hull.simplices]
    volumes = np.abs(np.linalg.det(simplices - origin))
    centres = (simplices.sum(axis=1) + origin) / (points.shape[1] + 1)
    return (centres * volumes[:, None]).sum(axis=0) / volumes.sum()


def halfspaces(points):
    """Rows (a, b) with a.x + b <= 0."""
    return ConvexHull(points).equations


def shift(rows, vector):
    """Half-spaces of P - vector."""
    out = rows.copy()
    out[:, -1] += rows[:, :-1] @ vector
    return out


def volume(rows, scale):
    """Volume of an intersection of half-spaces, computed in coordinates divided by scale."""
    rows = np.hstack([rows[:, :-1] * scale, rows[:, -1:]])
    rows = rows / np.linalg.norm(rows[:, :-1], axis=1)[:, None]
    dim = rows.shape[1] - 1
    lp = linprog(np.r_[np.zeros(dim), -1.0], A_ub=np.hstack([rows[:, :-1], np.ones((len(rows), 1))]),
                 b_ub=-rows[:, -1], bounds=[(None, None)] * dim + [(0, None)])
    if lp.status != 0 or lp.x[-1] < 1e-12:
        return 0.0
    corners = HalfspaceIntersection(rows, lp.x[:-1]).intersections
    return ConvexHull(corners).volume * float(np.prod(scale))


# 1. Theorem A: the families K_i and the products.
def block_body(n, block, M):
    others = [l for l in range(n) if l not in block]
    vertices = []
    for signs in itertools.product([-1.0, 1.0], repeat=len(block)):
        x = np.zeros(n)
        x[list(block)] = signs
        vertices.append(x)
    for l in others:
        x = np.zeros(n)
        x[l] = M
        vertices.append(x)
    return np.array(vertices)


for n, sizes in [(2, (1, 1)), (3, (1, 2)), (3, (1, 1, 1)), (3, (3, 0)), (4, (2, 2)), (4, (1, 1, 1, 1))]:
    M = 1e4
    start, lazy, direct = 0, [], []
    for a in sizes:
        points = block_body(n, tuple(range(start, start + a)), M)
        rows = halfspaces(points)
        lazy.append(shift(rows, centroid(points)))
        # translate so that the cube [-1, 1]^n almost fits
        place = np.ones(n) * 1.0
        place[start:start + a] = 0.0
        direct.append(shift(rows, place))
        start += a
    one = np.ones(n)
    ratio = volume(np.vstack(lazy), one) / volume(np.vstack(direct), one)
    target = math.prod(((a + 1) / (n + 1)) ** a for a in sizes)
    assert abs(ratio - target) < 5e-3, (n, sizes, ratio, target)
    print(f"Theorem A  n={n} blocks={sizes}: ratio {ratio:.5f}, product {target:.5f}")
for n in range(3, 200):
    assert (n + 1) ** 2 > 2 * (2 * n + 1)

# 2. Lemma 1: mean of s = (1 + n * mean of t) / (n + 1), by Monte Carlo on random polytopes.
for n in (2, 3):
    points = rng.normal(size=(9, n))
    rows = halfspaces(points)
    v = rng.normal(size=n)
    v /= np.linalg.norm(v)
    heights = points @ v
    top, bottom = heights.max(), heights.min()
    apex = points[heights.argmin()]
    box = points.min(axis=0) + rng.random((400000, n)) * np.ptp(points, axis=0)
    inside = box[(box @ rows[:, :-1].T + rows[:, -1] <= 0).all(axis=1)]
    s = (top - inside @ v) / (top - bottom)
    step = (inside - apex) @ rows[:, :-1].T
    slack = -(rows[:, :-1] @ apex + rows[:, -1])
    with np.errstate(divide="ignore", invalid="ignore"):
        reach = np.where(step > 1e-12, slack / step, np.inf)
    reach[:, slack < 1e-9] = np.inf
    last = apex + (inside - apex) * reach.min(axis=1)[:, None]
    t = (top - last @ v) / (top - bottom)
    exact = (top - centroid(points) @ v) / (top - bottom)
    assert abs((1 + n * t.mean()) / (n + 1) - exact) < 4e-3
    print(f"Lemma 1    n={n}: mean of s {exact:.4f}, formula {(1 + n * t.mean()) / (n + 1):.4f}")


# 3. Theorem B: the 2n bodies of Proposition 3 for several selectors.
def steiner_weights(vertices, samples=400000):
    u = rng.normal(size=(samples, vertices.shape[1]))
    best = (u @ vertices.T).argmax(axis=1)
    return np.bincount(best, minlength=len(vertices)) / samples


def simplex(n, exponents, T):
    r = np.array([T ** e for e in exponents], dtype=float)
    return r, np.vstack([np.zeros(n), np.diag(r)])


def family_ratio(n, omitted, weights, T):
    """Efficiency bound for the family of Proposition 3; weights maps scales to barycentric coordinates."""
    k = [q for q in range(n, -1, -1) if q != omitted]
    m = [max(q, 1) for q in k]
    blocks, position = {}, 0
    for i in range(n, 0, -1):
        size = n - i + 1
        blocks[i] = list(range(position, position + size))
        position += size
    high = list(range(position, position + n - 1))
    sigma = [blocks[i][m[i - 1] - 1] for i in range(1, n + 1)]
    s = np.array([float(T) ** e for e in sigma])
    lazy, direct = [], []
    for i in range(1, n + 1):
        exponents = blocks[i] + high[:i - 1]
        r, vertices = simplex(n, exponents, T)
        p = weights(vertices) @ vertices
        free = [q for q in range(1, n - i + 2) if q != m[i - 1]]
        beta = {}
        for l in range(1, n + 1):
            beta[l] = m[i - 1] if l == i else (n - i + 1 + l if l < i else free.pop(0))
        # half-spaces of the simplex: -x_q <= 0 and sum x_q / r_q <= 1, rows in the coordinates of the simplex
        rows = np.vstack([np.hstack([-np.diag(1 / r), np.zeros((n, 1))]), np.r_[1 / r, -1.0]])
        for tau in (1, -1):
            signs = np.ones(n)
            critical = 1 if k[i - 1] == 0 else -1  # sign of x in the critical outer normal
            signs[i - 1] = tau * critical
            others = [l for l in range(n) if l != i - 1]
            permutation = np.zeros((n, n))
            for l in range(1, n + 1):
                permutation[l - 1, beta[l] - 1] = signs[l - 1]
            if np.linalg.det(permutation) < 0:
                permutation[others[0]] *= -1
            turned = np.hstack([rows[:, :-1] @ permutation.T, rows[:, -1:]])
            lazy.append(shift(turned, permutation @ p))
            # place the box [0, s]: start from its corner in the coordinates of the simplex
            corner = np.zeros(n)
            for l in range(1, n + 1):
                if permutation[l - 1, beta[l] - 1] < 0:
                    corner[beta[l] - 1] = s[l - 1]
            direct.append(shift(turned, permutation @ corner))
    a, b = volume(np.vstack(lazy), s), volume(np.vstack(direct), s)
    # b belongs to one admissible placement, so a / b bounds the efficiency from above
    return a / b


def fixed(values):
    return lambda vertices: np.array(values)


for n in (2, 3):
    T = 3000
    kappa = (2 / (n + 1)) ** n
    trials = {"centroid": [1 / (n + 1)] * (n + 1)}
    for q in range(6):
        w = rng.dirichlet(np.ones(n + 1))
        trials[f"random {q}"] = w
    for name, w in trials.items():
        ratios = [family_ratio(n, j, fixed(w), T) for j in range(n + 1)]
        products = [math.prod(2 * w[q] for q in range(n + 1) if q != j) for j in range(n + 1)]
        # other facets may cut the selected intersection further, so the product is only an upper bound
        assert all(x < y + 1e-2 for x, y in zip(ratios, products)), (name, ratios, products)
        assert min(ratios) < kappa + 1e-2
    print(f"Theorem B  n={n}: centroid families {[round(family_ratio(n, j, fixed(trials['centroid']), T), 4) for j in range(n + 1)]}, bound {kappa:.4f}")
    _, vertices = simplex(n, range(1, n + 1), T)
    weights = steiner_weights(vertices)
    limit = [2.0 ** -n] + [2.0 ** -(n - q + 1) for q in range(1, n + 1)]
    assert np.abs(weights - limit).max() < 5e-3
    ratio = family_ratio(n, n, fixed(limit), T)
    target = 2.0 ** (1 - n * (n + 1) / 2)
    assert ratio < target + 1e-2 and target < kappa
    print(f"Theorem B  n={n}: Steiner family {ratio:.5f}, bound {target:.5f}")

# 4. Theorem D in dimension one, by integration on a grid.
for m in (2, 3, 4):
    delta = 1e-3
    x = np.linspace(-delta / 2, delta / 2, 2001)
    aligned = np.trapezoid(np.exp(-(m - 1) * (x + 1)), x) if hasattr(np, "trapezoid") else np.trapz(np.exp(-(m - 1) * (x + 1)), x)
    x = x + delta / 2
    best = np.trapezoid(np.exp(-(m - 1) * x), x) if hasattr(np, "trapezoid") else np.trapz(np.exp(-(m - 1) * x), x)
    assert abs(aligned / best - math.exp(-(m - 1))) < 2e-3
    print(f"Theorem D  n=1 m={m}: ratio {aligned / best:.5f}, constant {math.exp(-(m - 1)):.5f}")

# 5. Theorem E: random offcenter supersets of a random polytope never cut the claimed core,
#    and the cones of the proof reach its support function.
for n in (2, 3):
    found = 0
    for _ in range(300):
        A = rng.normal(size=(n + 1 + rng.integers(0, 3), n))
        A = A - centroid(A)
        B = np.vstack([A, rng.normal(size=(rng.integers(1, 4), n)) * rng.uniform(0.5, 4)])
        c = centroid(B)
        rows = halfspaces(B)
        if (rows[:, :-1] @ ((n + 1) * c) + rows[:, -1] > 1e-9).any():
            continue
        found += 1
        core = np.vstack([n * A] + [A - a for a in A]) / (n + 1)
        assert (core @ rows[:, :-1].T + rows[:, -1] + rows[:, :-1] @ c <= 1e-9).all()
    for _ in range(20):
        A = rng.normal(size=(n + 1, n))
        A = A - centroid(A)
        v = rng.normal(size=n)
        v /= np.linalg.norm(v)
        h, back, zeta = (A @ v).max(), (-A @ v).max(), 1e-3
        H = max(back, (n - 1) * h) + zeta
        level = (n * h - H) / (n + 1)
        assert -H <= (n + 1) * level <= h + 1e-12
        assert abs(h - level - (max(n * h, h + back) + zeta) / (n + 1)) < 1e-12
    assert found > 20
    print(f"Theorem E  n={n}: {found} random offcenter supersets respect the core")
print("all checks passed")
