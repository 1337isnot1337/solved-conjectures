"""Exact checks of the endpoint expansion and window averaging bounds."""

from fractions import Fraction as F
from random import Random


def profile(x):
    # Bounded 1-Lipschitz triangular wave of period two.
    y = x % 2
    return min(y, 2-y)


def check(rng):
    t = F(rng.randrange(-60, 61), 13)
    length = rng.randrange(12, 500)
    for sign in (-1, 1):
        beta = F(rng.randrange(-100, 101), 20*length)
        endpoint = t + sign*(length+beta)
        # Select U so that this is exactly a boundary point.
        u = ((endpoint-t)**2 - length**2)/8 - profile(endpoint)
        approximation = F(4, length)*(u+profile(t+sign*length))
        assert abs(approximation-beta) <= F(23, length**2)

    base = rng.randrange(10, 90)
    step = rng.randrange(-base, base+1)
    word = [rng.randrange(-8, 9) for _ in range(4*base)]
    s1 = sum(word[base:2*base])
    s2 = sum(word[base+step:2*base+step])
    assert abs(s1-s2) <= 16*abs(step)


if __name__ == "__main__":
    rng = Random(657)
    for _ in range(1200):
        check(rng)
    print("Verified 1200 exact tangent-endpoint and translated-average cases.")
