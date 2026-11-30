"""Finite checks of kernel centering and the squared-distance linearization."""

from fractions import Fraction as F
from random import Random


def verify():
    rng = Random(657)
    # Fourth roots of unity. All sums are exact in this small integer range.
    root = [1, 1j, -1, -1j]
    for _ in range(1500):
        mu = [rng.randrange(1, 12) for _ in range(4)]
        total = sum(mu)
        ker = [rng.randrange(-8, 9) for _ in range(4)]
        k = rng.randrange(1, 4)
        m = [sum(mu[x] * root[(-j*x) % 4] for x in range(4)) for j in range(4)]
        khat = [sum(ker[x] * root[(-j*x) % 4] for x in range(4)) for j in range(4)]
        row = [sum(ker[(x-y) % 4] * mu[y] for y in range(4)) for x in range(4)]
        direct = 4 * sum(mu[x] * (total*root[(-k*x) % 4] - m[k]) * row[x]
                         for x in range(4))
        formula = sum(khat[j] * m[j] * (total*m[(k-j) % 4] - m[k]*m[-j])
                      for j in range(1, 4))
        assert direct == formula
        # The even-mode filter of a point mass and its antipodal copy.
        assert root[(-k*2) % 4] == (-1)**k

        r = F(rng.randrange(25, 76), 100)
        delta = F(rng.randrange(1, 20), 1000)
        z1, z2 = (F(rng.randrange(-100, 101), 100) for _ in range(2))
        cos = F(rng.randrange(-100, 101), 100)
        p, q = r + delta*z1, r + delta*z2
        exact = p*p + q*q - 2*p*q*cos
        ref = 2*r*r*(1 - cos)
        linear = ref + delta*ref*(z1 + z2)/r
        assert exact - linear == delta*delta*(z1*z1 + z2*z2 - 2*z1*z2*cos)
    print("Verified 1500 exact centered Fourier and radial-expansion cases.")


if __name__ == "__main__":
    verify()
