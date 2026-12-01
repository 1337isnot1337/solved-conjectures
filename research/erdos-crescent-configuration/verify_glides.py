#!/usr/bin/env python3
"""Exact checks of the reversing-coset identity and axis match formula."""
from collections import Counter
from fractions import Fraction as Q
from itertools import permutations
from random import Random


def mul(z, w):
    x, y = z
    a, b = w
    return x*a-y*b, x*b+y*a


def sub(z, w):
    return z[0]-w[0], z[1]-w[1]


def conj(z):
    return z[0], -z[1]


def norm(z):
    return z[0]**2 + z[1]**2


def action(g, p, reverse=False):
    a, b = g
    return sub(mul(a, conj(p) if reverse else p), (-b[0], -b[1]))


def classes(points):
    bins = {}
    for p, q in permutations(points, 2):
        d = norm(sub(q, p))
        bins.setdefault(d, []).append((p, q))
    return bins


def direct_inverse_product(u, x):
    a, b = u
    c, d = x
    return mul(conj(a), c), mul(conj(a), sub(d, b))


def reversing_map(p, q, r, s):
    d = sub(q, p)
    k = norm(d)
    a = mul(sub(s, r), (Q(d[0], k), Q(d[1], k)))
    return a, sub(r, mul(a, conj(p)))


def check(points):
    whole = Counter()
    for segs in classes(points).values():
        p, q = segs[0]
        d = sub(q, p)
        k = norm(d)
        B = []
        for r, s in segs:
            a = mul(sub(s, r), (Q(d[0], k), Q(-d[1], k)))
            B.append((a, sub(r, mul(a, p))))
        H = reversing_map(p, q, p, q)
        H_a, H_b = H
        D = Counter(direct_inverse_product(u, x) for u in B for x in B)
        R = Counter(reversing_map(p, q, r, s) for p, q in segs for r, s in segs)
        def h_conj(h):
            a, b = h
            c = mul(H_a, mul(conj(a), conj(H_a)))
            return c, action(H, action(h, H_b), True)
        assert sum(v*v for v in R.values()) == sum(v*D[h_conj(a)] for a,v in D.items())
        assert sum(v*v for v in R.values()) <= sum(v*v for v in D.values())
        whole.update(R)
    for g, w in whole.items():
        matched = sum(action(g, p, True) in points for p in points)
        assert w == matched*(matched-1)


def check_axis(p, q, u):
    x, y = u
    v = -y, x
    def dot(z, w):
        return z[0]*w[0]+z[1]*w[1]
    s = dot(sub(q, p), u)
    h = (dot(p, v)+dot(q, v))/2
    j = 2*(h-dot(p, v))
    assert (p[0]+j*v[0]+s*u[0], p[1]+j*v[1]+s*u[1]) == q


if __name__ == '__main__':
    rng = Random(217)
    grid = [(x,y) for x in range(-3,4) for y in range(-3,4)]
    for _ in range(100):
        ps = set(rng.sample(grid,rng.randrange(3,10)))
        check(ps)
        for p in ps:
            for q in ps:
                t = Q(rng.randrange(-10,11),rng.randrange(1,11))
                check_axis(p,q,((1-t*t)/(1+t*t),2*t/(1+t*t)))
    print('100 exact reversing-energy and signed-axis inventories passed')
