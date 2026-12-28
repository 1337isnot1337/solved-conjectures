#!/usr/bin/env python3
"""Finite checks for PROOF.md. The proof does not depend on them.

1. In Z_n * Z_3 = <w> * <e>: the polygon complex X of Section 3, the three
   polygons at an edge, the links of vertices, and the endpoints of bridges.
2. In Z_3 * Z_3: the number of elements of each syllable length, and the
   regions of the plane 3-regular tree in Section 2.
3. The planar duality of Section 2 on finite pieces of the tree.
4. The numbers used in Lemmas 6 and 8 and in Remark 2.
"""
from fractions import Fraction
import random
import sys

def need(condition):
    """Stop with an error. Unlike assert, this also works under python -O."""
    if not condition:
        raise SystemExit("CHECK FAILED in line %d" % sys._getframe(1).f_lineno)


# ---------- free product Z_a * Z_b, elements are tuples of (factor, exponent)
class Free:
    def __init__(self, orders):
        self.o = orders
    def mul(self, x, y):
        x = list(x)
        for f, k in y:
            if x and x[-1][0] == f:
                k = (x[-1][1] + k) % self.o[f]
                x.pop()
                if k:
                    x.append((f, k))
            else:
                x.append((f, k))
        return tuple(x)
    def inv(self, x):
        return tuple((f, self.o[f] - k) for f, k in reversed(x))
    def power(self, x, k):
        r = ()
        for _ in range(k):
            r = self.mul(r, x)
        return r


def part1(n):
    L = Free([n, 3])
    w, e = ((0, 1),), ((1, 1),)
    wi = L.inv(w)
    e1 = L.mul(L.mul(wi, e), w)                      # eta'
    c_gens = [e, L.inv(e), e1, L.inv(e1)]

    def coset(x, sub):                               # canonical name of x*sub
        return min(L.mul(x, s) for s in sub)
    E = [(), e, L.inv(e)]
    E1 = [(), e1, L.inv(e1)]
    W = [L.power(w, j) for j in range(n)]

    def in_C(x):                                     # is x in <eta, eta'>?
        while x:
            if x[0][0] == 1:                         # begins with eta^k
                x = L.mul(L.inv((x[0],)), x)
            elif x[0] == (0, n - 1) and len(x) > 1:  # begins with w^-1 eta^k
                x = L.mul(L.inv(L.mul(L.mul(wi, (x[1],)), w)), x)
            else:
                return False
        return True

    # C is generated freely enough: words of syllable length l are distinct
    ball = {()}
    layer = {(): None}
    counts = [1]
    for l in range(1, 7):
        new = {}
        for x, last in layer.items():
            for t, g in ((0, e), (0, L.inv(e)), (1, e1), (1, L.inv(e1))):
                if t != last:
                    y = L.mul(x, g)
                    need(y not in ball and y not in new)
                    need(in_C(y))
                    new[y] = t
        ball |= set(new)
        layer = new
        counts.append(len(new))
        need(len(new) == 2 ** (l + 1))

    rng = random.Random(1)
    for _ in range(200):
        h = ()
        for _ in range(rng.randrange(6)):
            h = L.mul(h, rng.choice(W[1:]))
            h = L.mul(h, rng.choice(E))
        # the edge h<eta> joins hC and h w C, for every representative
        for s in E:
            need(in_C(L.mul(L.inv(h), L.mul(h, s))))
            a, b = L.mul(h, w), L.mul(L.mul(h, s), w)
            need(in_C(L.mul(L.inv(a), b)))
        need(not in_C(L.mul(L.inv(h), L.mul(h, w))))
        # three polygons at the edge
        need(len({coset(L.mul(h, s), W) for s in E}) == 3)
        # nodes of the link at the link edge h, and the link edges at them
        b0, b1 = coset(h, E), coset(L.mul(h, wi), E)
        need(b0 != b1)
        for s in E:
            need(coset(L.mul(h, s), E) == b0)
        for s in E1:
            need(coset(L.mul(L.mul(h, s), wi), E) == b1)
        # bridges of the edge b0: six different endpoints
        ends = {L.mul(h, s) for s in E} | {L.mul(L.mul(h, s), w) for s in E}
        need(len(ends) == 6)
        # each vertex is an endpoint of two bridges
        need(L.mul(h, w) != L.mul(h, wi))
    # corners of one polygon are n different vertices, and two corners that are
    # not neighbours are not joined by an edge
    for i in range(n):
        for j in range(n):
            if i != j:
                need(not in_C(L.mul(L.inv(W[i]), W[j])))
    return counts


def part2():
    K = Free([3, 3])
    z, z1 = ((0, 1),), ((1, 1),)
    c = K.mul(z, z1)
    ci = K.inv(c)
    rng = random.Random(2)

    def region_right(k, towards_z, steps):
        """Follow the boundary, turning the same way at each node."""
        out = []
        for _ in range(steps):
            out.append(k)
            k = K.mul(k, z if towards_z else z1)
            towards_z = not towards_z
        return out
    for _ in range(200):
        k = ()
        for _ in range(rng.randrange(8)):
            k = K.mul(k, rng.choice([z, z1, K.inv(z), K.inv(z1)]))
        b = region_right(k, True, 8)
        x = k
        for i in range(0, 8, 2):                     # k c^j and k c^j zeta
            need(b[i] == x and b[i + 1] == K.mul(x, z))
            x = K.mul(x, c)
        # the other side of the edge k is the region of k zeta^-1
        b = region_right(K.mul(k, K.inv(z)), True, 2)
        need(b[1] == k)
        # the two regions at k differ: zeta is not a power of c
    p = q = ()
    for _ in range(20):
        p, q = K.mul(p, c), K.mul(q, ci)
        need(p != z and q != z)
    return True


def part3(depth=5, trials=200):
    """A finite analogue: in a plane tree with leaves on a circle, wire the
    leaves.  F* = a random spanning tree of the wired graph.  The dual edges of
    the other edges form a spanning tree on the regions."""
    # plane 3-regular tree: nodes are words, regions are gaps between leaves
    nodes = [()]
    edges = []
    leaves = []

    def grow(v, d):
        kids = 3 if v == () else 2
        for i in range(kids):
            u = v + (i,)
            nodes.append(u)
            edges.append((v, u))
            if d == 1:
                leaves.append(u)
            else:
                grow(u, d - 1)
    grow((), depth)
    pos = {u: i for i, u in enumerate(leaves)}
    m = len(leaves)

    def span(u):
        idx = [i for w, i in pos.items() if w[:len(u)] == u]
        return min(idx), max(idx)
    # region i lies between leaf i-1 and leaf i; the edge (v,u) separates
    # region span(u)[0] from region span(u)[1]+1
    dual = {e: (span(e[1])[0], (span(e[1])[1] + 1) % m) for e in edges}
    rng = random.Random(3)
    for _ in range(trials):
        par = {}

        def find(x):
            while par.get(x, x) != x:
                x = par[x]
            return x
        order = edges[:]
        rng.shuffle(order)
        kept = set()
        for v, u in order:
            a, b = find(v), find('leaf' if u in pos else u)
            if a != b:
                par[a] = b
                kept.add((v, u))
        par = {}
        cnt = 0
        for e in edges:
            if e not in kept:
                a, b = map(find, dual[e])
                need(a != b)                        # no cycle
                par[a] = b
                cnt += 1
        need(cnt == m - 1)                          # connected
    return m


def part4():
    n = 100
    # Lemma 6(b): (1-p_1)^3 = 3/(n-1) = 1/33 < 1/8, and y >= 0.7 is preserved
    d = Fraction(3, n - 1)
    need(d == Fraction(1, 33) and d < Fraction(1, 8))
    y = Fraction(7, 10)
    need((1 - float(1 - d * y) ** (n - 1)) ** 2 > 0.7)
    # Lemma 6(a): (n-1)/(8 n^3) < 1/(4 n^2)
    need(Fraction(n - 1, 8 * n ** 3) < Fraction(1, 4 * n * n))
    # Lemma 5: (n-3) + 2(n-2)/6 < 2n leaves room for the error term
    need((n - 3) + Fraction(2 * (n - 2), 6) < 2 * n)
    # Lemma 8: r = 1/33 + small <= 1/16, sum_{l>=3} 2^(l+1) 4^l r^(l-2) = 128
    r = Fraction(1, 16)
    s = sum(Fraction(2) ** (l + 1) * 4 ** l * r ** (l - 2) for l in range(3, 60))
    need(s < 128 and 128 - s < Fraction(1, 10 ** 9))
    need(sum(Fraction(3 * 2 ** j, 4 ** (j + 1)) for j in range(60)) < Fraction(3, 2))
    # orbifold Euler characteristics and the first l2-Betti number
    chi_A = 2 - 4 * Fraction(2, 3)
    chi_L = Fraction(1, n) + Fraction(1, 3) - 1
    chi_C = Fraction(2, 3) - 1
    need(chi_A == 2 * chi_C)                        # A = C *_Z C'
    need(-(chi_A + chi_L - chi_C) == Fraction(99, 100))


if __name__ == "__main__":
    print("part 1", part1(100), part1(7)[:3])
    print("part 2", part2())
    print("part 3 regions", part3())
    part4()
    print("part 4 ok")
    print("PASS")
