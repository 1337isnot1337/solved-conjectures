#!/usr/bin/env python3
"""Check the nonhorizontal-plane reduction over rationals."""
from fractions import Fraction as Q
from random import Random


def add(v, w):
    return v[0]+w[0], v[1]+w[1]


def conj(v):
    return v[0], -v[1]


def mul(v, w):
    return v[0]*w[0]-v[1]*w[1], v[0]*w[1]+v[1]*w[0]


def score(k):
    return k*(k-1)


rng = Random(6571182)
on = off = rich = 0
for i in range(800):
    t, x, d, e = (Q(rng.randrange(-8, 9), rng.randrange(1, 8)) for _ in range(4))
    center = (x, (e-d*t)/2 + (Q(1, 7) if i % 4 == 0 else 0))
    a = ((t*t-1)/(t*t+1), 2*t/(t*t+1))
    b = mul((1-a[0], -a[1]), center)
    shift = (d, e)
    v = add(mul(a, shift), b)
    zero = add(v, mul(a, conj(v))) == (0, 0)
    assert zero == (i % 4 != 0)
    if not zero:
        off += 1
        continue
    on += 1

    def g(z):
        return add(mul(a, z), b)

    def s_inv(z):
        return conj(add(z, (-d, -e)))

    def reflect(z):
        return add(mul(a, conj(z)), v)

    # Seed actual matches, including a fixed point of the rotation.
    A = {center}
    for _ in range(4):
        z = (Q(rng.randrange(-5, 6)), Q(rng.randrange(-5, 6)))
        A.update((z, g(z)))
    P = A | {s_inv(z) for z in A}
    m = sum(g(z) in A for z in A)
    rich += m >= 2
    assert all(reflect(s_inv(z)) == g(z) for z in A)
    assert all(reflect(reflect(z)) == z for z in P)
    f = sum(reflect(z) == z for z in P)
    B = sum(reflect(z) in P and reflect(z) != z for z in P)
    assert score(m) <= B*B + 2*B*f + score(f)

assert rich == on
print(f"Checked {on} on-plane and {off} off-plane motions; {rich} rich examples.")
