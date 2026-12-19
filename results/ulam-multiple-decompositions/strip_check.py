"""Exact checks of the asymmetric branching order. Only the standard library."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import lcm
from random import Random


def parameters(r):
    lo, rho = Q(1, r-2), Q(1, 4*r)
    for s in (lo, lo+rho, lo+4*rho, (1+lo)/2, Q(1), 1+rho/2):
        delta = min(rho, (s-lo)/4)
        N = r+delta
        v = N*s/r
        a = (1+delta-v)/(r-4)
        C, T = 1+v, N+v
        assert (1+2*delta)/(r-2) <= v <= 1+delta
        assert 0 <= a < 1 and 2*a <= C and 1+delta-(r-3)*v <= min(a, 1)
        scale = lcm(N.denominator, a.denominator, C.denominator)
        yield scale, int(N*scale), int(C*scale), int(a*scale), int(T*scale)


def test_order(F, par):
    r, V = len(F).bit_length()-1, len(F)-1
    unit, N, C, a, T = [u*F[V] for u in par]
    W = [x*par[-1] for x in F]
    assert W[V] == T
    pts = [1 << i for i in range(r)]
    rates = [0, unit]+[unit+a]*(r-4)+[unit, 0]
    P = [sum(rates[:i]) for i in range(r+1)]
    assert P[-1] == N-C

    def inc(x, S):
        return W[x | S]-W[S]

    def terminal(x):
        return T-W[V-x]

    def arcs(z, domain=pts):
        return [y for y in domain if y != z and inc(y, z) > C]

    def complete(first, end=(), method="scores"):
        order = list(first)
        prefixes = [0]
        for x in first:
            prefixes.append(prefixes[-1] | x)
        left = [x for x in pts if x not in order and x not in end]
        while left:
            if method == "max":
                x = max(left, key=lambda y: inc(y, prefixes[-1]))
            elif method == "min":
                x = min(left, key=lambda y: inc(y, prefixes[-1] | end[0]))
            else:
                def score(y):
                    return max(inc(y, S)-P[i] for i, S in enumerate(prefixes) if i)
                x = max(left, key=score)
            left.remove(x)
            order.append(x)
            prefixes.append(prefixes[-1] | x)
        return order+list(end)

    def valid(order):
        assert sorted(order) == pts
        S = 0
        for i, x in enumerate(order):
            for j in range(i, r):
                B = P[j+1]-P[i]
                if B and inc(order[j], S)+B > N:
                    return False
            S |= x
        return True

    x = max(pts, key=W.__getitem__)
    E = [y for y in pts if W[V-y] < C+a]
    if W[x] >= C:
        rest = [y for y in pts if y != x]
        last = [y for y in rest if W[V-y]-W[x] < a]
        if last and max(inc(y, x) for y in rest) <= C:
            kind = "large-min"
            order = complete([x], last[:1], "min")
        else:
            kind = "large-max"
            order = complete([], method="max")
    elif len(E) >= 2:
        for y, z in combinations(E, 2):
            start = [u for u in pts if u not in (y, z) and max(inc(y, u), inc(z, u)) <= C]
            if start:
                kind = "exception-last"
                order = complete(start[:1], [y, z])
                break
        else:
            assert len(E) == 2
            x, y = sorted(E, key=lambda u: -sum(inc(u, z) > C for z in pts if z not in E))
            kind = "exception-first"
            order = complete([x, y])
    elif E:
        x, = E
        other = [y for y in pts if y != x]
        choices = [z for z in other if not arcs(z, other)]
        z = max(choices, key=lambda y: W[y | x])
        kind = "one"
        order = complete([x, z] if inc(x, z) > N-unit else [z, x])
        if not valid(order):
            t = order[-1]
            assert r == 5 and terminal(t) < a and t in choices
            kind = "one-retry"
            order = complete([next(u for u in choices if u != t), t, x])
    else:
        z = min(pts, key=terminal)
        if terminal(z) >= a:
            kind = "regular"
            order = complete([next(y for y in pts if len(arcs(y)) <= r-3)])
        elif arcs(z):
            kind = "small-arc"
            order = complete([z])
            if len(arcs(z)) > r-3 or not valid(order):
                kind = "small-arc-retry"
                order = complete([arcs(z)[0]])
        else:
            kind = "small"
            order = complete([z])
            if not valid(order):
                kind = "small-retry"
                order = complete([z, order[-1]])
    assert valid(order), (r, par, kind, F, order)
    return kind


def main():
    rng = Random(17210)
    counts = Counter()
    for r in range(5, 11):
        params = list(parameters(r))
        for trial in range(180):
            # Sums of nonnegative convex functions of cardinalities of intersections.
            F = [0]*(1 << r)
            for _ in range(rng.randint(1, 1+trial % (2*r))):
                mask = rng.randrange(1, 1 << r)
                threshold = rng.randrange(mask.bit_count())
                weight = rng.randint(1, 50)
                for S in range(len(F)):
                    F[S] += weight*max(0, (S & mask).bit_count()-threshold)
            for par in params:
                counts[test_order(F, par)] += 1
    print("Asymmetric orders", sum(counts.values()), dict(counts))


if __name__ == "__main__":
    main()
