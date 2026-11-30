"""Exact algebraic checks for the local parabolic model."""
from fractions import Fraction as F
from random import Random


def main():
    rng = Random(657)
    for _ in range(1800):
        # Each interval has complementary constant A' and B'.
        ls = [F(rng.randrange(1, 20), 17) for _ in range(12)]
        rho = [F(rng.randrange(1, 10), 10) for _ in ls]
        aa = bb = ss = integral = cross = F(0)
        for width, p in zip(ls, rho):
            q = 1-p
            integral += q*(ss*width+width**2/2)
            cross += q*(aa*width+p*width**2/2)
            aa += p*width
            bb += q*width
            ss += width
        assert integral-bb**2/2 == cross
        k = F(rng.randrange(1, 20), rng.randrange(1, 20))
        x, y = [F(rng.randrange(-40, 41), 11) for _ in range(2)]
        f = lambda z: k*z*z/2 + 3*z - 5
        dual = lambda z: (z-3)**2/(2*k)+5
        dx = (k*y+3)-(k*x+3)
        assert f(y)-f(x)-(k*x+3)*(y-x) == k*(y-x)**2/2
        assert dual(k*x+3)-dual(k*y+3)-y*(-dx) == dx**2/(2*k)
    print("Passed 1,800 exact Stieltjes and conjugacy checks.")


if __name__ == "__main__":
    main()
