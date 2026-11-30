"""Exact geometric and scale checks for the localization arguments."""
from fractions import Fraction as F
from random import Random


def main():
    rng = Random(657)
    for _ in range(1600):
        e = F(rng.randint(1, 10), 100)
        delta = e*e
        # Normal and tangent coordinates of a point in a frame whose
        # normal is only O(sqrt(delta)) away from radial.
        p = (F(1, 2), e * F(rng.randint(-10, 10), 10))
        a = delta**2 * F(rng.randint(-10, 10), 10)
        b = delta**3 * F(rng.randint(-10, 10), 10)
        q = (p[0]+a, p[1]+b)
        det = p[0]*q[1]-p[1]*q[0]
        assert abs(det) <= 2*e**5
        assert p[0]*q[0]+p[1]*q[1] > F(1, 5)

        # Exact signed normal angle offsets on a cyclic integer grid.
        r = rng.randint(1, 100)
        period = 400*r
        start = rng.randrange(period)
        signs = [rng.randrange(-2*r, 2*r+1) for _ in range(3)]
        vertices = [start]
        for gap in signs:
            vertices.append((vertices[-1]+period//2+gap) % period)
        cell_start = start//r*r
        for j, p in enumerate(vertices):
            shift = (p-cell_start-j*(period//2)) % period
            assert min(shift, period-shift) <= (1+2*j)*r
    print("Passed 1,600 exact rectangle and cyclic localization checks.")


if __name__ == "__main__":
    main()
