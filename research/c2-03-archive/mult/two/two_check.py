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
    fixed = x >= x0
    b = (C-T-(0 if fixed else a))/(q-2)
    if fixed:
        assert (q-1)*T >= Z and T-b >= G and b >= G
    else:
        assert q-2 <= b <= a and 2*b >= a+G and T >= G+a
        assert (q-2)*(T-s) >= a+G
    if fixed and q == 6:
        c = (C-T-G)/4
        a = c+G
        E = T+G+a
        assert E <= 2*T and E <= T+2*c and C-a > Z/2 and Z-3*T > 2*G
        assert 3*(T+c) >= Z and 4*T+2*a >= Z and 4*G <= T and 2*(C-a)-a > Z
        assert Z-3*T-2*a <= a and 3*T+c-2*a > E and 3*T-2*(Z-3*T-2*a) > E
        b = a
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
    if fixed and q == 6:
        c = (C-T-a)//3
        gap = Z-T-C
        rates = [0, 0, a, c, c, c, 0]
        if len(exc) >= 3:
            start = sorted(pts, key=lambda y: y in exc)[:3]
            tail = [y for y in exc if y not in start and inc(y, sum(start)) <= T][:2]
            z = next(y for y in rest(start+tail) if inc(y, sum(start[:2])) <= T)
            finish('seven-last', start+rest(start+tail+[z])+[z]+tail, rates)
        elif exc:
            y, z = (exc+rest(exc))[:2]
            eligible = [u for u in rest([y, z]) if inc(y, z+u) <= C-a]
            if eligible:
                for u in eligible:
                    order = complete([z, u, y], rates, 2)
                    if verify(order, rates):
                        finish('seven-prescribed', order, rates)
                        return
                raise AssertionError('No successful eligible start')
            finish('seven-initial', complete([y, z], rates, 2), rates)
        else:
            pair = next(p for p in combinations(pts, 2)
                        if sum(inc(y, sum(p)) <= T for y in rest(p)) >= 3)
            high = [y for y in rest(pair) if 2*inc(y, sum(pair)) > Z-2*gap]
            if len(high) == 2:
                pair = high if W[sum(high)] >= 2*gap else rest([*pair, *high])[:2]
            finish('seven', complete(pair, rates, 2), rates)
        return
    if fixed:
        rates = [0, 0]+[b]*(q-2)+[0]
        if len(exc) >= 3:
            start = sorted(pts, key=lambda y: y in exc)[:3]
            tail = [y for y in exc if y not in start and inc(y, sum(start)) <= T][:2]
            z = next(y for y in rest(start+tail) if inc(y, sum(start[:2])) <= T)
            finish('fixed-last', start+rest(start+tail+[z])+[z]+tail, rates)
        elif exc:
            y = exc[0]
            for pair in combinations(rest([y]), 2):
                if set(exc[1:]) <= set(pair) and inc(y, sum(pair)) <= C-b:
                    finish('fixed-prescribed', complete([*pair, y], rates, 2), rates)
                    return
            pair = (exc+rest(exc))[:2]
            finish('fixed-initial', complete(pair, rates, 2), rates)
        else:
            pair = next(p for p in combinations(pts, 2)
                        if sum(inc(y, sum(p)) <= T for y in rest(p)) >= 3)
            finish('fixed', complete(pair, rates, 2), rates)
        return

    if u <= C-a:
        rates = [a, 0]+[b]*(q-2)+[0]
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

    rates = [0, a]+[b]*(q-2)+[0]
    if u >= C-a:
        finish('second-large', complete([], rates), rates)
    if u > s:
        return
    if not exc:
        z = next(z for z in pts if sum(inc(y, z) <= T for y in rest([z])) >= 2)
        order = complete([z], rates, 1)
        if verify(order, rates):
            finish('second', order, rates)
        else:
            finish('second-restart', complete(order[-1:], rates, 1), rates)
    elif len(exc) < 3:
        for y in exc:
            for z in rest([y]) if len(exc) == 1 else set(exc)-{y}:
                if inc(y, z) <= C-a:
                    finish('second-prescribed', complete([z, y], rates, 1), rates)
                    return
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
    for q in range(6, 11):
        eta = Q(1, 100*q**4)
        x0 = q/(q-2-(q-1)*eta)
        V = (1 << (q+1))-1
        stop = Q(41, 10) if q == 6 else Q(q+1)
        for trial in range(220):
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
            for x in (Q(0), x0/2, x0-eta, x0, (stop+x0)/2, stop):
                test(q, x, values, counts)
    print("Two fewer inputs", sum(counts.values()), dict(sorted(counts.items())))


if __name__ == "__main__":
    main()
