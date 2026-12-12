"""Exact supplemental checks of the one-centre tree ordering."""

from collections import Counter
from fractions import Fraction
from functools import cache
from math import lcm
from random import Random


def check(q, lam, terms):
    r = q+1
    p = (q+1)//2+1
    M = q-p
    pts = [1 << i for i in range(r)]
    V = sum(pts)

    @cache
    def weight(S):
        return sum(a*max(0, (S & A).bit_count()-t) for A, t, a in terms)

    t = lam/q
    b = (1-t)/p
    den = lcm(t.denominator, b.denominator)
    unit = den*weight(V)
    t, b, lam = [int(x*unit) for x in (t, b, lam)]
    E = lam-unit+b
    assert b >= t and E <= min(M*t, unit-b)
    assert 2*(unit-2*b) >= lam and (p-1)*(t+b) >= lam
    assert all(d*(unit-min(d, p-1)*b) >= lam for d in range(2, q-1))

    def W(S):
        return weight(S)*(lam//weight(V))

    def inc(y, S):
        return W(S | y)-W(S)

    if any(lam-W(V-y) > unit for y in pts):
        return None
    rates = [0, b]+[0]*(M-1)+[b]*(p-1)+[0]
    assert len(rates) == r and sum(rates) == unit-t
    P = [sum(rates[:i]) for i in range(r+1)]
    exc = [x for x in pts if W(V-x) < E]
    others = [x for x in pts if x not in exc]
    if not exc:
        z = next(z for z in pts if sum(inc(y, z) <= t for y in pts if y != z) >= 2)
    elif len(exc) == 1:
        y, = exc
        z = next((z for z in others if inc(y, z) <= unit-b), y)
    else:
        z = (others or pts)[0]
    left = [x for x in pts if x != z]
    B = [x for x in left if x in exc]
    H = [x for x in left if x not in exc and inc(x, z) > t]
    assert sum(inc(x, z) <= t for x in left) >= 2
    assert all(inc(x, z) <= unit-b for x in B)

    order = [z]
    force = len(B)+len(H) <= M
    if force:
        order += (B+H+[x for x in left if x not in B+H])[:M]
        left = [x for x in left if x not in order]
    start = len(order)
    prefixes = [sum(order[:i]) for i in range(start+1)]
    while left:
        def score(x):
            return max(inc(x, prefixes[i])-t-P[i] for i in range(start, len(prefixes)))
        y = max(left, key=score)
        if score(y) <= 0:
            y = next((x for x in left if x not in exc), left[0])
        order.append(y)
        left.remove(y)
        prefixes.append(prefixes[-1] | y)
    assert sorted(order) == pts
    for j, y in enumerate(order):
        for i in range(j+1):
            assert inc(y, prefixes[i])+P[j+1]-P[i] <= unit, (q, order, i, j, terms)
    size = "none" if not exc else "one" if len(exc) == 1 else "many"
    return size+("-block" if force else "-score")


def main():
    rng = Random(1815)
    counts = Counter()
    for q in (*range(6, 15), 19, 24, 30):
        V = (1 << (q+1))-1
        hi = Fraction(q, (q+1)//2+2)
        for trial in range(100):
            # Each summand is convex in an intersection size.
            terms = []
            for _ in range(1+trial % 9):
                A = rng.randint(1, V)
                terms.append((A, rng.randrange(A.bit_count()), rng.randint(1, 20)))
            for lam in (Fraction(1), (1+hi)/2, hi):
                key = check(q, lam, terms)
                if key:
                    counts[key] += 1
        # A prescribed set of positions has terminal increment exactly one.
        for m in (1, 2, q//2, q+1):
            A = (1 << m)-1
            num, den = hi.numerator, hi.denominator
            terms = [(A, m-1, den*(q+1)-num), (V, 0, num-den)]
            key = check(q, hi, terms)
            assert key
            counts[key] += 1
    print("Verified orders", sum(counts.values()), dict(sorted(counts.items())))


if __name__ == "__main__":
    main()
