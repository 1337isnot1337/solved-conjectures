"""Exact tests of the two transitions, trial sets, and end conditions."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations
from math import lcm
from random import Random


def check(q, lam, terms):
    pts = [1 << i for i in range(q+1)]
    V = sum(pts)

    def raw(S):
        return sum(a*max(0, (A & S).bit_count()-h) for A, h, a in terms)

    t1, t2, t3, t4, t5 = [lam/(q+1-i) for i in range(1, 6)]
    d = 2-lam
    T = max(t1, min(t2, t3-d/2))
    three = d/2 >= t3-t2
    s = t3-T if three else Q(0)
    b = Q(3, 10)
    assert t5-t3 > t3-t1 and t2+t4 >= 2*t3
    assert T == (t3-s if three else t2)
    assert s <= d/2 and s < Q(1, 120)
    unit = lcm(120, *(x.denominator for x in (lam, T, s, b)))*raw(V)
    lam, T, s, b = [int(x*unit) for x in (lam, T, s, b)]
    scale = lam//raw(V)

    def inc(y, S):
        return scale*(raw(S | y)-raw(S))

    if any(inc(y, V-y) > unit for y in pts):
        return
    zlen = 3 if three else 2
    left = pts[:]
    retries = 0

    def block(S, size, theta, bound):
        nonlocal retries
        chosen = []
        while (y := next((x for x in left if inc(x, S) > theta), None)):
            chosen.append(y)
            S |= y
            left.remove(y)
        missing = size-len(chosen)
        assert missing >= 0
        trial = left[:]
        while True:
            assert len(trial) >= missing
            extra, trial = trial[:missing], trial[missing:]
            U = S | sum(extra)
            out = [x for x in left if not U & x]
            y = next((x for x in out if inc(x, U) > bound), None)
            if y is None:
                left[:] = out
                return chosen+extra
            retries += 1
            if y in trial:
                trial.remove(y)

    Z = block(0, zlen, 2*unit//3, 83*unit//120)
    if three:
        z = next(x for x in Z if all(inc(y, x) <= unit-s for y in Z if y != x))
        Z = [z]+[x for x in Z if x != z]
    B = block(sum(Z), 11, unit//6, b)
    low = [x for x in left if inc(x, sum(Z)) <= T]
    if len(low) >= 8:
        Y = next(Y for Y in combinations(low[:8], 3)
                 if all(inc(y, V-sum(Y)) <= unit-b-s for y in Y))
        P = next(P for P in combinations(Y, 2)
                 if all(inc(y, V-sum(P)) <= unit-s for y in P))
        Y = [y for y in Y if y not in P]+list(P)
    else:
        # Test the two end conditions directly on nearly uniform examples.
        # Interchangeable coordinates need only zlen representatives.
        classes = {}
        for x in pts:
            key = tuple(bool(x & A) for A, _, _ in terms)
            classes.setdefault(key, []).append(x)
        choices = [x for group in classes.values() for x in group[:zlen]]
        for z in permutations(choices, zlen):
            def eligible(y, extra):
                return (inc(y, z[0]) <= T+extra and
                        inc(y, sum(z)) <= T+s+extra)
            pair = [x for x in pts if x not in z and eligible(x, 0)][:2]
            if len(pair) != 2:
                continue
            w = next((x for x in pts if x not in z and x not in pair and eligible(x, s)), None)
            if w is not None:
                Z, Y = list(z), [w]+pair
                break
        else:
            raise AssertionError((q, lam, terms))
        B = [x for x in pts if x not in Z+Y][:11]
    X = [x for x in pts if x not in Z+B+Y]
    order = Z+B+X+Y
    rates = ([0, s, 0] if three else [0, 0])+[b]+[0]*10
    rates += [unit-T-2*b-2*s]+[0]*(len(X)-1)+[b, s, 0]
    assert min(rates) >= 0 and sum(rates) == unit-T and sorted(order) == pts
    # For each interval of equal prefix rates the longest prefix is strongest.
    prefixes = {}
    S = total = 0
    for y, rate in zip(order, rates, strict=True):
        prefixes[total] = S
        total += rate
        for u, A in prefixes.items():
            assert inc(y, A)+total-u <= unit
        S |= y
    return zlen, len(low) < 8, bool(retries)


def main():
    counts = Counter()
    rng = Random(1815)
    for q in (240, 241, 300):
        V = (1 << (q+1))-1
        transition = [2/(1+Q(2, q-2)-Q(2, j)) for j in (q, q-1)]
        for lam in (Q(1), *transition, sum(transition)/2, Q(2)):
            families = [[(V, h, 1)] for h in (0, 1, 2, 3, 5, q//2)]
            families += [[((1 << (q-i))-1, h, 1)] for i in (1, 2) for h in (0, 1)]
            families += [[(3, 1, 1), (12, 1, 1)], [(7, 2, 1), (56, 2, 1)]]
            for _ in range(15):
                # Each term is convex and increasing in the intersection size.
                t = []
                for _ in range(rng.randint(2, 7)):
                    m = rng.choice((1, 2, 3, 5, q//2))
                    A = sum(1 << i for i in rng.sample(range(q+1), m))
                    t.append((A, m-1, rng.randint(1, 50)))
                families.append(t)
            for terms in families:
                key = check(q, lam, terms)
                if key:
                    counts[key] += 1
    print("Orders", sum(counts.values()), dict(sorted(counts.items())))


if __name__ == "__main__":
    main()
