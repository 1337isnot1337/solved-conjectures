"""Arithmetic and direct tree tests for uniformities seven and eight. No solver needed."""

from collections import Counter
from fractions import Fraction as Q
from math import lcm
from random import Random


def bounds(H):
    delta = H-Q(1, 2)
    X = max(Q(0), delta)
    K1, K2, K3, K4 = [H-Q(1, 7-j) for j in range(1, 5)]
    t = min(Q(1, 4), Q(2, 9)-2*delta/3)
    p = (1-t)/2
    S, B = H-t, max(Q(0), H-p)
    W = S-X
    if H <= Q(8, 15):
        assert S == max(K3, Q(5, 9)*(3*H-1))
        assert 2*X >= 2*H-1
        assert 2*W >= 3*H-1 and B+X/2 <= W
        assert W+2*(B+X/2) == S+2*B >= 3*H-1
        assert 2*X+K4 <= S and X+K3 <= S
        assert B+K4 <= S and 2*B+3*X/2 <= S
        assert W+X == S <= K2
    if H < Q(11, 24):
        return None
    if H <= Q(11, 20):
        t = max(t, Q(1, 5))
        assert (1-t)/2 <= H+t-Q(1, 3)
        assert Q(1, 5) <= t <= Q(1, 4)
        rates = (0, 0, Q(1, 3)-t, 0, H-Q(1, 3), 0, 0)
        assert sum(rates) == min(S, K2)
        if H == Q(11, 20):
            assert sum(rates) == X+K3
    else:
        s = min(delta, Q(1, 12))
        rates = (0, s, 0, Q(1, 4)+delta-2*s, s, s, 0)
        assert sum(rates) == min(X+K3, K1)
    assert min(rates) >= 0
    return rates


def test_order(H, rates, terms):
    V = (1 << len(rates))-1
    w = [sum(k*max(0, (A & B).bit_count()-d) for B, d, k in terms)
         for A in range(V+1)]
    scale = lcm(H.denominator, *(x.denominator for x in rates))
    cap = int(scale*H)*w[V]
    pts = [1 << i for i in range(len(rates))]
    if any(scale*(w[V]-w[V-x]) > cap for x in pts):
        return False
    costs = [int(scale*b)*w[V] for b in rates]

    def search(prefix):
        i = len(prefix)-1
        if i == len(pts):
            return True
        used = prefix[-1]
        for x in pts:
            if x & used:
                continue
            if all(scale*(w[A+x]-w[A])+sum(costs[j:i+1]) <= cap
                   for j, A in enumerate(prefix)):
                if search(prefix+[used+x]):
                    return True
        return False

    assert search([0]), (H, terms)
    return True


def seven():
    # Piecewise linear comparisons on intervals between these breakpoints.
    knots = [Q(1, 3), Q(3, 8), Q(11, 24), Q(1, 2), Q(8, 15),
             Q(11, 20), Q(7, 12), Q(1)]
    assert [7-1/h for h in knots[2:]] == [
        Q(53, 11), 5, Q(41, 8), Q(57, 11), Q(37, 7), 6]
    points = sorted(set(knots+[(x+y)/2 for x, y in zip(knots, knots[1:])]))
    rng = Random(1240807)
    counts = Counter()
    for H in points:
        rates = bounds(H)
        if rates is None:
            continue
        examples = [[(127, d, 1)] for d in range(7)]
        examples += [[(7, 0, 2), (7, 1, 1)], [(7, 2, 1), (56, 2, 1)]]
        for _ in range(50):
            terms = []
            for _ in range(rng.randint(2, 7)):
                B = rng.randint(1, 127)
                terms.append((B, rng.randrange(B.bit_count()), rng.randint(1, 20)))
            examples.append(terms)
        for terms in examples:
            if test_order(H, rates, terms):
                counts[str(H)] += 1
    print("Seven", "parameters", len(points), "sample orders", sum(counts.values()), dict(counts))


def eight():
    rng = Random(1240808)
    counts = Counter()
    for delta in [Q(1, 30), Q(1, 21), Q(2, 35), Q(1, 10), Q(1, 2)]:
        H = Q(1, 2)+delta
        s = min(60*delta, Q(24, 7))
        T, h = 12-s, 60*delta-s
        assert 7*T >= 60 and 2*T <= 20
        assert 14+2*s < 21 and 2+3*s <= 12+s and 2+3*s < 2*T
        assert 16-T < T and 60-3*T < 40 and 2*T+3*(12+s) > 60
        assert 12+3*T >= 40-s and 2*(3*s-8) < T
        rates = tuple(Q(x, 60) for x in (0, s, 0, 8+h, 0, 10, s, 0))
        assert sum(rates) == min(H-Q(1, 7), delta+H-Q(1, 5))
        if delta == Q(1, 30):
            assert sum(rates) == H-Q(1, 6)
        examples = [[(255, d, 1)] for d in range(8)]
        examples += [[(3, 1, 4), (252, 3, 2)], [(15, 2, 3), (240, 2, 1)]]
        for _ in range(50):
            terms = []
            for _ in range(rng.randint(2, 8)):
                B = rng.randint(1, 255)
                terms.append((B, rng.randrange(B.bit_count()), rng.randint(1, 20)))
            examples.append(terms)
        for terms in examples:
            if test_order(H, rates, terms):
                counts[str(delta)] += 1
    print("Eight", "deltas", len(counts), "sample orders", sum(counts.values()), dict(counts))


if __name__ == "__main__":
    seven()
    eight()
