"""Exact auxiliary checks for signed arclength and chord orientation."""
from fractions import Fraction as F
from random import Random


def unit(t):
    return ((1-t*t)/(1+t*t), 2*t/(1+t*t))


def main():
    rng = Random(657)
    for _ in range(1500):
        t = F(rng.randrange(-30, 31), 100)
        v = F(rng.randrange(-12, 13), 100)
        a, b, m = unit(t-v), unit(t+v), unit(t)
        # The normalized chord towards the first point between a and -b
        # is the normalized sum a+b. Its tangent projections have
        # opposite signs at the two normals (without taking square roots).
        chord = tuple(x+y for x, y in zip(a,b))
        da = -chord[0]*a[1]+chord[1]*a[0]
        db = -chord[0]*b[1]+chord[1]*b[0]
        assert da == -db and da*v >= 0
        assert sum(x*y for x,y in zip(chord,m)) > 0
        u, w = [F(rng.randrange(-50, 51), 73) for _ in range(2)]
        e = F(1, 20)
        e1, e2 = [e*F(rng.randrange(-10, 11), 10) for _ in range(2)]
        signed_residue = (1+e1)*u-(1+e2)*w
        if u*w <= 0:
            assert (1-e)*(abs(u)+abs(w)) <= abs(signed_residue)
        assert abs(u-w) <= abs(signed_residue)+e*(abs(u)+abs(w))
    print("Passed 1,500 exact orientation and signed-transport checks.")


if __name__ == "__main__":
    main()
