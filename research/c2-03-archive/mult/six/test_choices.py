"""Exact supplemental tests of the sparse choices for two fewer inputs."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import lcm
from random import Random


def test(q, x, values, counts):
    r, F, C = q+1, q*q, q*q-q-1
    eta = Q(1, 100*q**4)
    x0 = q/(q-2-(q-1)*eta)
    Z, T, G = F+x, q+(1-eta)*x, 1+eta*x
    a = q-1-Q(1, 8*q)
    s = (q-2+eta)*x
    assert q == 5 and x <= x0
    b = Z/2-T-a
    c = a-G
    E = T+G+a
    fixed = False
    assert 2*G <= min(b,c) and max(b,c) <= a
    assert 3*(T-s) >= a+G and E <= 2*T <= C-a and E <= T+b+c
    assert C-b-c == T+a+b == Z/2 and C-a-b == Z/2-G
    assert 5*T >= Z and min(3*(T+a),3*(T+b)) > Z > 6*a
    assert s+2*G < Z/2-G and 2*(T+b)-a > E
    assert 3*(C-a)-2*a > Z
    if x <= Q(103,100):
        assert 2*(C-a)-a > Z and 3*T-2*s > E
    if Z > 3*T+2*a:
        assert x < Q(103,100)
    V = (1 << r)-1
    pts = [1 << i for i in range(r)]
    scale = lcm(*(v.denominator for v in (Z, T, b, a, s)))
    W = [v*int(Z*scale) for v in values]
    C, T, Z, a, b, s = (int(v*scale)*values[V] for v in (C, T, Z, a, b, s))
    assert W[V] == Z
    if any(Z-W[V-y] > C for y in pts):
        return
    heavy = sorted(pts, key=W.__getitem__, reverse=True)
    u = W[heavy[0]]

    def inc(y, S):
        return W[S | y]-W[S]

    def rest(order):
        return [y for y in pts if y not in order]

    def verify(order, rates):
        assert len(rates) == r and sum(rates) == C-T and sorted(order) == pts
        S = 0
        for i, y in enumerate(order):
            cost = 0
            for j in range(i, r):
                cost += rates[j]
                if inc(order[j], S)+cost > C:
                    return False
            S |= y
        return True

    def complete(start, rates, offset=0):
        out = list(start)
        prefixes = [0]
        for y in start:
            prefixes.append(prefixes[-1] | y)
        while len(out) < r:
            def score(y):
                if not offset:
                    return inc(y, prefixes[-1])
                return max(inc(y, S)-sum(rates[:i])
                           for i, S in enumerate(prefixes) if i >= offset)
            z = max(rest(out), key=score)
            out.append(z)
            prefixes.append(prefixes[-1] | z)
        return out

    def finish(method, order, rates):
        assert verify(order, rates), (method, q, x, values, order, rates)
        counts[method] += 1

    exc = [y for y in pts if W[V-y] < Z-C+(b if fixed else a)]
    c = C-T-a-2*b
    if u <= C-a:
        rates = [a, 0]+[b,c,b,0]
        if len(exc) < 2 or (len(exc) == 2 and all(W[y] <= T for y in rest(exc))):
            start = (exc+[y for y in heavy if y not in exc])[:2]
            finish('first-greedy', complete(start, rates), rates)
        elif u > T:
            start = heavy[:1]
            tail = [y for y in exc if y not in start][:2]
            finish('first-large', start+rest(start+tail)+tail, rates)
        else:
            start = sorted(pts, key=lambda y: y in exc)[:2]
            tail = [y for y in exc if y not in start and inc(y, sum(start)) <= T][:2]
            finish('first-last', start+rest(start+tail)+tail, rates)

    rates = [0, a]+[b,c,b,0]
    if u >= C-a:
        finish('second-large', complete([], rates), rates)
    if u > s:
        return
    if not exc:
        z = next(z for z in pts if sum(inc(y, z) <= T for y in rest([z])) >= 2)
        high = [y for y in rest([z]) if inc(y,z) > C-a-b]
        if len(high) >= 2:
            z = rest([z]+high[:2])[0]
        order = complete([z], rates, 1)
        if verify(order, rates):
            finish('second', order, rates)
        else:
            finish('second-restart', complete(order[-1:], rates, 1), rates)
    elif len(exc) < 3:
        for y in exc:
            for z in rest([y]) if len(exc) == 1 else set(exc)-{y}:
                if inc(y, z) <= C-a:
                    order = complete([z,y],rates,1)
                    if verify(order,rates):
                        finish('second-prescribed', order, rates)
                        return
        assert len(exc)==2
        if any(inc(y, sum(exc)-y) <= C-a for y in exc):
            high = set(next(t for t in rest(exc) if inc(t,y) > T) for y in exc)
            z,t = rest(exc+list(high))[:2]
        else:
            z = min(rest(exc), key=lambda y: inc(y, sum(exc)))
            t = min(rest(exc+[z]), key=lambda y: inc(y, sum(exc)+z))
        last = next(y for y in rest(exc+[z, t]) if inc(y, z) <= T)
        finish('second-pair', [z, t]+rest(exc+[z, t, last])+[last]+exc, rates)
    else:
        start = sorted(pts, key=lambda y: y in exc)[:2]
        low = [y for y in rest(start) if inc(y, sum(start)) <= T]
        tail = [y for y in low if y in exc][:2]
        z = next(y for y in low if y not in tail)
        finish('second-last', start+rest(start+tail+[z])+[z]+tail, rates)


def main():
    rng = Random(17212)
    counts = Counter()
    for q in range(5, 6):
        eta = Q(1, 100*q**4)
        x0 = q/(q-2-(q-1)*eta)
        V = (1 << (q+1))-1
        stop = Q(41, 10) if q == 6 else Q(q+1)
        for trial in range(3000):
            # Convex functions of intersection cardinalities, including
            # weights concentrated on one or two positions.
            pieces = [(1, 0, q*q-q-2), (V, 0, 2)] if trial == 0 else []
            if trial == 1:
                pieces = [(3, 1, q*q-q-2), (V, 0, 2)]
            if not pieces:
                for _ in range(rng.randint(1, 2+trial % 12)):
                    mask = rng.randint(1, V)
                    pieces.append((mask, rng.randrange(mask.bit_count()), rng.randint(1, 24)))
            values = [sum(w*max(0, (S & mask).bit_count()-t) for mask, t, w in pieces)
                      for S in range(V+1)]
            for x in (Q(0), x0/2, Q(103,100), x0-eta, x0):
                test(q, x, values, counts)
    print("Two fewer inputs", sum(counts.values()), dict(sorted(counts.items())))


if __name__ == "__main__":
    main()
