"""Finite cross-checks for SPACING.md. Run with Python 3.10 or later."""

from collections import defaultdict
from itertools import combinations, combinations_with_replacement, product

if not __debug__:
    raise SystemExit("Run without -O so that assertions are enabled.")


def check_seven():
    # A = all odd numbers in [1, 2N] together with twice E.
    p, q, w, n = 19200, 19392, 96001, 230400
    band = [1, 5, 7, 8, 9, 10, 15, 20, 24, 29, 31, 33, 35, 41, 45, 49, 52,
            58, 68, 73, 76, 80, 81, 83, 84, 86, 87, 93, 95]
    R = {p + 2*t for t in band}
    E = R | {w, 46080, n}
    evens = {2*x for x in E}
    assert min(E) >= 1 and max(E) <= n
    assert all(x % 2 == 0 and p <= x <= q for x in R)
    assert 100*(q-p) <= p and 2*p <= w and w % 2 == 1
    assert len(R)*(len(R)-1) > (q-p+1)*4

    # In any one-parity quartet, the three pairs of opposite edge
    # averages have a common sum S. The three unordered pairs are
    # different since equal averages of adjacent edges are impossible.
    pairs = defaultdict(list)
    for i, j in combinations_with_replacement(sorted(E), 2):
        pairs[i+j].append((i, j))
    quartets = set()
    for S, ps in pairs.items():
        for three in combinations(ps, 3):
            for x, y, z in product(*three):
                b = x+y+z-S
                Q = tuple(sorted([b, 2*x-b, 2*y-b, 2*z-b]))
                assert len(set(Q)) == 4
                assert all(i+j in evens for i,j in combinations(Q, 2))
                quartets.add(Q)
    assert quartets and all(x % 2 == 0 for Q in quartets for x in Q)
    # A fifth member of this parity must form an allowed sum with Q[0].
    for Q in quartets:
        for i in E:
            c = 2*i - Q[0]
            assert c in Q or any(c+x not in evens for x in Q)

    # Seven would therefore split as four even and three odd summands.
    # The three pair averages recover the remaining three integers.
    triples = []
    for i, j, k in combinations(sorted(E), 3):
        T = i+j-k, i+k-j, j+k-i
        if T[0] % 2 == 1:
            triples.append(T)
    for Q in quartets:
        for T in triples:
            assert min(Q)+min(T) < 1 or max(Q)+max(T) > 2*n

    lo, hi = 2*p-q, 2*q-p
    L = (w+2-lo+1)//2
    tail = sorted(x for x in E if x % 2 == 0 and x >= L)
    D = min(w+lo-2, 2*n-w-hi)
    assert len(tail) >= 2
    assert all(v-u > D for u,v in combinations(tail,2))
    bound = (n-L)//(D+1)+1
    assert len(tail) <= bound
    print(f"#866: {len(R)} band points, {len(quartets)} quartets, {len(triples)} odd triples, "
          f"no seven. Tail {tail}, D={D}, upper bound {bound}.")


if __name__ == "__main__":
    check_seven()
