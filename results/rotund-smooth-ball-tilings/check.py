"""Numerical sanity test of the norm in PROOF.md on one finite configuration (dimension 17).

Usage: python3 check.py [SEED] [--control no-penalty|nan|bad-extension]

It is not part of the proof and proves nothing about the infinite construction.
Exit status 0 means that every sampled quantity was finite and within the tolerances below.
Any failure raises CheckFailed and gives a nonzero exit status, also under `python3 -O`.
A control damages the norm on purpose, so a run with a control has to fail.
"""
import argparse
import itertools
import math

import numpy as np

# Centres must be farther apart than 2 by more than the rounding error of the bisection.
MIN_GAP = 1e-6
# Largest accepted error in quantities that are equal, or ordered, in exact arithmetic.
TOL = 1e-9
SAMPLES = 400


class CheckFailed(Exception):
    pass


def require(ok, message):
    if not ok:
        raise CheckFailed(message)


def finite(value, name):
    require(math.isfinite(value), f"{name} is not finite: {value}")
    return value


parser = argparse.ArgumentParser()
parser.add_argument("seed", nargs="?", type=int, default=1)
parser.add_argument("--control", choices=["no-penalty", "nan", "bad-extension"])
args = parser.parse_args()
rng = np.random.default_rng(args.seed)

added = []  # added[n]: coordinates added at step n
points = []  # points[i]: the point x_i covered by the ball with centre x_i + e_i
penalties = []  # penalties[n]: functionals and constants K used by the norm of step n + 1


def dim(n):
    return sum(map(len, added[:n]))


def norm(n, z):
    """Norm of the space X_n, found by bisection."""
    if n == 0:
        return 0.0
    z = np.asarray(z, float)[: dim(n)]
    if not z.any():
        return 0.0
    m = dim(n - 1)
    q = norm(n - 1, z[:m]) ** 2 + float(z[m:] @ z[m:])
    functionals, constants = penalties[n - 1]
    values = np.abs(functionals @ z) if len(constants) else np.zeros(0)

    def psi(r):
        return q / r**2 + float(np.sum(constants * np.maximum(values / r - 1, 0) ** 2))

    finite(psi(q**0.5), "penalty sum")
    low, high = q**0.5, 3.0001 * q**0.5
    for _ in range(60):
        middle = (low + high) / 2
        if psi(middle) <= 1:
            high = middle
        else:
            low = middle
    if args.control == "bad-extension" and n == len(added):
        high *= 1 + 1e-6
    return finite(high, "norm")


def padded(x, size):
    return np.concatenate([x, np.zeros(size - len(x))])


def centre(i, size):
    c = padded(points[i], size)
    c[i] += 1
    return c


def step(bases):
    """Add one coordinate and one centre for each point in bases."""
    n, m = len(added), dim(len(added))
    size = m + len(bases)
    points.extend(np.asarray(b, float) for b in bases)
    functionals, constants = [], []
    for j in range(m, size):
        xj = padded(points[j], size)
        for i in range(j):
            if i < m and xj[i] != 0:  # type A
                v = (centre(i, size) - xj)[:m]
                s = min(1, norm(n, v) - 1)
                require(s > 0, f"point {j} is already covered by ball {i}")
                gradient, h = np.zeros(size), 1e-5
                for k in range(m):
                    e = np.zeros(m)
                    e[k] = h
                    gradient[k] = (norm(n, v + e) - norm(n, v - e)) / (2 * h)
                functional = (1 - s / 4) * gradient
                functional[j] = -(1 - s / 4)
            else:  # type B
                y = padded(points[i], size) - xj
                k = int(np.argmax(np.abs(y)))
                require(y[k] != 0 and k not in (i, j), f"no usable coordinate for pair {i}, {j}")
                mu = min(1, abs(y[k])) / 2
                delta = 2 * mu**2 / 3
                functional = np.zeros(size)
                functional[k] = mu * np.sign(y[k])
                functional[i] += 1 - delta
                functional[j] -= 1 - delta
            value = finite(functional @ (centre(i, size) - centre(j, size)), "functional value")
            require(value > 2, f"functional does not separate the pair {i}, {j}: {value}")
            functionals.append(functional)
            constants.append((value / 2 - 1) ** -2)
    constants = np.array(constants)
    if args.control == "no-penalty":
        constants = 0 * constants
    if args.control == "nan" and len(constants):
        constants[0] = np.nan
    added.append(list(range(m, size)))
    penalties.append((np.array(functionals).reshape(len(functionals), size), constants))


def uncovered(n, x):
    return all(norm(n, centre(i, dim(n)) - x) > 1 + 1e-4 for i in range(dim(n)))


def build():
    step([np.zeros(0)])
    step([np.array([a]) for a in (-0.01, -0.6, 2.02, 3.1)])
    for count in (6, 6):
        n, m = len(added), dim(len(added))
        bases = []
        while len(bases) < count:
            i = rng.integers(m)
            w = rng.normal(size=m) * (rng.random(m) < 0.6)
            if not w.any():
                continue
            w /= norm(n, w)
            x = centre(i, m) + w * (1 + rng.choice([0.003, 0.05, 0.4, 1.5]))
            if uncovered(n, x):
                bases.append(x)
        step(bases)


def verify():
    n, size = len(added), dim(len(added))
    m = dim(n - 1)
    centres = [centre(i, size) for i in range(size)]
    distance = min(norm(n, a - b) for a, b in itertools.combinations(centres, 2))
    require(distance > 2 + MIN_GAP, f"two centres are too close: {distance}")
    unit = max(abs(norm(n, e) - 1) for e in np.eye(size))
    require(unit <= TOL, f"a new direction does not have length 1: error {unit}")
    extension, convexity, samples = 0.0, math.inf, 0
    while samples < SAMPLES:
        a, b = rng.normal(size=(2, size)) * (rng.random((2, size)) < 0.5)
        if not a[:m].any() or not b.any():
            continue
        a, b = a / norm(n, a), b / norm(n, b)
        samples += 1
        require(norm(n, a) >= np.linalg.norm(a) - TOL, "norm is below the Euclidean norm")
        convexity = min(convexity, 2 - norm(n, a + b))
        old = np.where(np.arange(size) < m, a, 0)
        extension = max(extension, abs(norm(n, old) - norm(n - 1, old[:m])))
    require(convexity > TOL, f"a sampled pair is not strictly convex: {convexity}")
    require(extension <= TOL, f"the new norm does not extend the old one: error {extension}")
    print(f"dimension {size}, smallest distance of two centres {distance:.8f}")
    print(f"largest error in the unit vectors {unit:.1e}, in the extension {extension:.1e}")
    print(f"smallest 2 - |a + b| over {samples} random unit pairs {convexity:.6f}")
    print("all sampled checks passed")


build()
verify()
