"""Exact checks for the scale update and elementary projection estimate."""
from fractions import Fraction as F
from random import Random


def unit(t):
    return (1-t*t)/(1+t*t), 2*t/(1+t*t)


def main():
    alpha = F(3, 2)
    for j in range(1, 50):
        assert alpha == 2 - F(1, 2**j)
        assert 1 < alpha < 1+alpha/2 < 2
        alpha = 1+alpha/2
    rng = Random(657)
    for _ in range(2000):
        r = F(rng.randrange(2, 50), 100)
        d = r**2 * F(rng.randrange(-10, 11), 20)
        t = r * F(rng.randrange(-10, 11), 10)
        w = r * F(rng.randrange(-10, 11), 10)
        a, b, c = unit(t), unit(t+d), unit(w)
        proj = sum((bj-aj)*cj for aj, bj, cj in zip(a,b,c))
        assert abs(proj) <= 20 * abs(d) * r
    print("Passed 49 exponent steps and 2,000 exact projection checks.")


if __name__ == "__main__":
    main()
