"""Exact supporting checks for the near-diameter completion argument."""
from fractions import Fraction as F
from random import Random


def dot(p, q):
    return sum(a * b for a, b in zip(p, q))


def polar(t):
    return ((1 - t * t) / (1 + t * t), 2 * t / (1 + t * t))


def main():
    rng = Random(657)
    for _ in range(1500):
        r = F(rng.randrange(45, 56), 100)
        b = F(rng.randrange(45, 56), 100)
        e = F(rng.randrange(1, 11), 100)
        t = e * F(rng.randrange(-10, 11), 10)
        u = polar(t)
        q = (-b, F(0))
        proj = dot(u, q)
        assert proj < -F(2, 5)
        assert (r + b)**2 - (r*r + b*b - 2*r*proj) == 2*r*b*(1-u[0])
        # Radial derivative ((s - proj)/distance) ≥ 1/2.
        s = r + F(rng.randrange(0, 100), 100)
        sq = s*s + b*b - 2*s*proj
        assert 4*(s - proj)**2 >= sq > 0
        # Rotating the short-angle q-facing ray changes squared distance
        # by O(e times the rotation parameter), not O(rotation) alone.
        step = e*e*F(rng.randrange(-10, 11), 10)
        v = polar(t + step)
        assert abs(2*r*dot((u[0]-v[0], u[1]-v[1]), q)) <= 8*e*abs(step)
    for n in range(2, 50):
        for missing in range(n):
            palette = set(range(n + missing))
            row = set(rng.sample(sorted(palette), n))
            band = set(range(rng.randrange(n + missing), n + missing))
            assert len(row & band) >= len(band) - missing
    print("Passed 1,500 rational geometric checks and 1,224 palette-window checks.")


if __name__ == "__main__":
    main()
