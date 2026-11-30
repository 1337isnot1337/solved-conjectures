"""Exact identities for the motion-law checkpoint, not a finite proof of a limit."""

from fractions import Fraction
from itertools import product


def add(z, w):
    return z[0] + w[0], z[1] + w[1]


def neg(z):
    return -z[0], -z[1]


def sub(z, w):
    return add(z, neg(w))


def mul(z, w):
    x, y = z
    u, v = w
    return x*u-y*v, x*v+y*u


def conj(z):
    return z[0], -z[1]


def norm2(z):
    return z[0]**2 + z[1]**2


def div(z, w):
    return tuple(c/norm2(w) for c in mul(z, conj(w)))


def circle(t):
    return (1-t*t)/(1+t*t), 2*t/(1+t*t)


def main():
    one = (Fraction(1), Fraction(0))
    pts = [circle(Fraction(k, 9)) for k in range(-12, 13)]
    checks = nontranslations = 0
    for z, w, step, sign in product(pts, pts, pts[13:], (1, -1)):
        step2 = step if sign == 1 else conj(step)
        z2, w2 = mul(z, step), mul(w, step2)
        assert norm2(sub(z2, z)) == norm2(sub(w2, w))
        a = div(sub(w2, w), sub(z2, z))
        b = sub(w, mul(a, z))
        assert norm2(a) == 1
        if sign == 1:
            assert a == div(w, z) and b == (0, 0)
        else:
            assert a == neg(mul(div(w, z), conj(step)))
            assert b == mul(w, add(one, conj(step)))
        if a != one:
            c = div(b, sub(one, a))
            assert mul(sub(one, a), c) == b
            if sign == -1:
                # R=1: cos(alpha/2)^2=(1+Re step)/2,
                # sin(chi/2)^2=(1-Re a)/2.
                assert norm2(c) == (1+step[0])/(1-a[0])
            nontranslations += 1
        checks += 1
    print(f"{checks} rational motion identities; {nontranslations} center identities")


if __name__ == "__main__":
    main()
