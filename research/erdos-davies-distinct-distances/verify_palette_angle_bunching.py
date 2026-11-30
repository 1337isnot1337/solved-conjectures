"""Check the discrete folding identity and deterministic perturbed bulk windows."""

from itertools import product
from math import asin, cos, hypot, pi, sin
from random import Random


def fold(theta):
    z = theta % (2*pi)
    return min(z, 2*pi-z)


def phase(d):
    return 2*asin(min(d/2, 1))


def main():
    grids = 0
    for k in range(3, 46):
        def f(j):
            j %= k
            return min(j, k-j)
        for a, b in product(range(k), repeat=2):
            c = f(b-a)
            assert c in {f(s*f(a)+t*f(b)) for s, t in product((-1, 1), repeat=2)}
            grids += 1
    rng = Random(657)
    shells = 0
    for h in (1e-2, 1e-4, 1e-6):
        for _ in range(3000):
            angles = [rng.uniform(0, 2*pi) for _ in range(3)]
            radii = [1+rng.uniform(-h, h) for _ in angles]
            pts = [(r*cos(a), r*sin(a)) for r, a in zip(radii, angles)]
            dist = lambda i, j: hypot(pts[i][0]-pts[j][0], pts[i][1]-pts[j][1])
            r, u, v = dist(0, 1), dist(0, 2), dist(1, 2)
            if all(0.2 <= x <= 1.8 for x in (r, u, v)):
                err = min(abs(phase(v)-fold(s*phase(u)+t*phase(r)))
                          for s, t in product((-1, 1), repeat=2))
                assert err <= 15*h
                shells += 1
    print(f"{grids} integer folding cases and {shells} annular triangles passed")


if __name__ == "__main__":
    main()
