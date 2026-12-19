"""Small checks of the two independent polynomial blocks and the five-position tree."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement


def blocks(k):
    counts = Counter()
    for first in combinations(range(2*k), k):
        left = set(first)
        right = set(range(2*k))-left
        common = set(range(k-1))
        if len(left & common) >= 2 or len(right & common) >= k-1:
            counts["fixed"] += 1
            determined = left if len(left & common) >= 2 else right
            assert determined-common
            continue
        known = set(range(k))
        half, dimension = (left, 2) if k-1 in left else (right, k-1)
        assert len(half & known) == dimension
        counts["pivot" if half-known else "no-later-position"] += 1
    assert bool(counts["no-later-position"]) == (k == 2)
    return counts


def five():
    V = 31
    pts = [1 << i for i in range(5)]
    terms = [(A, h) for A in range(1, V+1) for h in range(A.bit_count())]
    modes = Counter()
    for (A, h), (B, k) in combinations_with_replacement(terms, 2):
        # Nondecreasing, convex functions of intersection sizes are supermodular.
        W = [max(0, (A & x).bit_count()-h)+2*max(0, (B & x).bit_count()-k)
             for x in range(V+1)]
        total = W[V]

        def inc(y, S):
            return W[y+S]-W[S]

        heavy = [(x, y) for x in pts for y in pts if x != y and 2*inc(y, x) > total]
        if not heavy:
            mode = "light"
            z = next(x for x in pts
                     if sum(4*inc(y, x) <= total for y in pts if x != y) >= 2)
        else:
            x, y = heavy[0]
            if (y, x) in heavy:
                mode = "cycle"
                rest = [v for v in pts if v not in (x, y)]
                z = next(v for v in rest if all(4*inc(u, v+x+y) <= total
                                                for u in rest if u != v))
            else:
                mode = "single"
                z = y
        low = [x for x in pts if x != z and 4*inc(x, z) <= total]
        P = next(P for P in combinations(low[:3], 2)
                 if all(2*inc(y, V-sum(P)) <= total for y in P))
        order = [z]+[x for x in pts if x != z and x not in P]+list(P)
        for lam in (Q(1), Q(4, 3), Q(7, 5), Q(3, 2)):
            if any(lam*inc(y, V-y) > total for y in pts):
                continue
            T = max(lam/4, lam-1)
            a = (1-T)/2
            prefix = [0, 0, a, a, 2*a, 2*a]
            for j, y in enumerate(order):
                for i in range(j+1):
                    assert lam*inc(y, sum(order[:i])) <= total*(1-prefix[j+1]+prefix[i])
            modes[mode, len(low) == 2] += 1
    return modes


if __name__ == "__main__":
    for k in range(2, 10):
        print("k", k, dict(blocks(k)))
    counts = five()
    print("Orders", sum(counts.values()), dict(sorted(counts.items())))
