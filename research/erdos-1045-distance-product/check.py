"""Numerical stress checks for the chain and chord inequalities. No dependencies."""

from math import cos, fsum, hypot, pi, sin, tan
from random import Random


def excess_cost(s, a, b):
    return (a - b)**2 / (hypot(a - b, s * (a + b)) + s * (a + b))


def check_chains(rng):
    for _ in range(15000):
        k = rng.randrange(2, 27)
        h = [rng.expovariate(1) for _ in range(k)]
        scale = 10**rng.uniform(-5, .18) / fsum(h)
        weights = [tan(x * scale) for x in h]
        total = fsum(weights)
        a = 1 + rng.random() * min(.4, 1.4 * total)
        radius = [a]
        noise = 10**rng.uniform(-9, 1)
        for i in range(1, k):
            c = a - (a - 1) * fsum(weights[:i]) / total
            radius.append(max(1e-6, c + noise * rng.uniform(-1, 1)))
        radius.append(1.)
        cost = fsum(excess_cost(s, x, y)
                    for s, x, y in zip(weights, radius, radius[1:]))
        assert excess_cost(total, a, 1) <= cost * (1 + 1e-9) + 1e-17


def check_chords(rng):
    for n in range(4, 65):
        h = pi / n
        for _ in range(40):
            radii = [1 + rng.random() * min(.4, 1.39 * tan(h)) for _ in range(n)]
            pts = [r * complex(cos(2*i*h), sin(2*i*h)) for i, r in enumerate(radii)]

            def chord_mean(k):
                return fsum(abs(pts[(i+k) % n] - p) for i, p in enumerate(pts)) / (2*n*sin(k*h))

            side = chord_mean(1)
            mean = fsum(radii) / n
            for k in range(2, n//2+1):
                factor = 0 if 2*k == n else k*tan(h)/tan(k*h)
                assert chord_mean(k) <= mean + factor * (side - mean) + 1e-11


if __name__ == "__main__":
    rng = Random(1045)
    check_chains(rng)
    check_chords(rng)
    print("15,000 chains and 2,440 polygons passed the floating-point checks.")
