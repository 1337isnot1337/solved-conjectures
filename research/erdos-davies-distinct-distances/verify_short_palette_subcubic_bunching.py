"""Exact auxiliary checks for the short-palette argument."""
from fractions import Fraction as F
from random import Random


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def unit(t):
    return ((1-t*t)/(1+t*t), 2*t/(1+t*t))


def main():
    rng = Random(657)
    for _ in range(1800):
        r = F(rng.randrange(1, 30), 100)
        a, b = unit(F(0)), unit(r)
        c = tuple((x-y)/2 for x, y in zip(a, b))
        h, k = r**2/3, r**2/5
        u = tuple(-h*x+k*y for x, y in zip(a, b))
        assert abs(dot(c, a)) <= r*r and abs(dot(c, b)) <= r*r
        assert dot(tuple(x+y for x,y in zip(c,u)), tuple(x+y for x,y in zip(c,u))) - dot(c,c) == 2*dot(c,u)+dot(u,u)
        x, y, z = (F(rng.randrange(-20, 21), 10) for _ in range(3))
        uv, uw, vw = abs(y-x), abs(z-x), abs(z-y)
        assert vw in (uv+uw, abs(uv-uw))
    print("Passed 1,800 exact perturbation and triangle closure checks.")


if __name__ == "__main__":
    main()
