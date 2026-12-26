"""Exact checks for large-sets.md, using only the standard library."""

from fractions import Fraction as Q
from itertools import combinations
from math import ceil, comb


def constants():
    lam = (Q(2, 5) - Q(1, 14)) / (Q(1, 2) - Q(1, 14))
    assert lam == Q(23, 30)
    assert 1 / (Q(1, 2) - Q(1, 14)) == Q(7, 3)
    assert 24 >= 7 * Q(7, 3)
    base = 1 + 7 * lam
    assert base == Q(191, 30)

    # Coefficients after clearing the denominator of the bound for r/n.
    assert Q(1, 4) == Q(7, 2) / 14
    assert -1 - (Q(5, 14) - Q(7, 2) / 2) == Q(11, 28)
    assert 1 + Q(5, 2) == Q(7, 2)

    # Exponentiate ten times the integral at (p,x) = (2/5,0).
    path = (Q(6, 10)**6 * Q(1, 10)) / (Q(5, 10)**5 * Q(2, 10)**2)
    assert path == Q(6**6, 5**5 * 2**2)
    assert base**5 > path**7
    assert base < 3**2


def check_levels(a, b, k, counts):
    n = a + b
    D = 1 + Q(6*b, a)
    r = a / D
    M = ceil(Q(n, 14))
    assert r <= M <= k
    for j in range(M):
        assert (j+1) * counts[j+1] >= (a-j*D) * counts[j]
    assert (M*D-a) * counts[M] >= 0

    # Compare (2) and the stronger target exactly by clearing the exponent.
    x = Q(b, n) - Q(1, 2)
    lam = Q(23, 30) / (1 + Q(7, 3)*x)
    for m in range(M+1):
        assert comb(b-m, k-m) >= comb(b, k) * lam**m
    value = sum(counts[m] * lam**m for m in range(M+1))
    rhs = (1 + D*lam)**r.numerator
    assert value**r.denominator >= rhs
    assert comb(b, k)**r.denominator * rhs >= comb(n-k, k)**r.denominator
    return value**r.denominator == rhs


def two_cliques():
    # For the complete bipartite cuts K_(14,14) and K_(14,15), these
    # triangles give two disjoint 7-cliques. Repeat one triangle for b=15.
    triples = [{offset + (i+j) % 7 for j in (0, 1, 3)}
               for offset in (0, 7) for i in range(7)]
    counts = [sum(all(len(set(S) & tri) <= 1 for tri in triples)
                  for S in combinations(range(14), m)) for m in range(4)]
    assert counts == [1, 14, 49, 0]
    assert check_levels(14, 14, 12, counts)  # equality in (2), r = M = 2
    assert not check_levels(14, 15, 12, counts)  # r < 2, M = 3


def example():
    # Complete bipartite crossing edges, one internal edge, repeated triangles.
    # Any different cut loses at least one complete bipartite edge.
    A, B = set(range(10)), set(range(10, 20))
    a, b, k = len(A), len(B), 8
    neighbors = {v: set(B if v in A else A) for v in A | B}
    neighbors[0].add(1)
    neighbors[1].add(0)
    triangles = [set(sorted(neighbors[v] & A)[-3:]) for v in B]
    counts = [0] * (k+1)
    blue = set()
    cascade = False
    for m in range(k+1):
        for selected in combinations(sorted(A), m):
            S = set(selected)
            if any(len(S & tri) > 1 for tri in triangles):
                continue
            counts[m] += 1
            R = set()
            while True:
                fort = (A - S) | R
                bad = [v for v in S if len(neighbors[v] & fort) == 1]
                if not bad:
                    break
                R.add(min((neighbors[min(bad)] & B) - R))
            assert len(R) <= m and fort
            assert all(len(neighbors[v] & fort) != 1 for v in (A | B) - fort)
            if S == {0, 2}:
                assert len(R) == 2
                cascade = True
            for extra in combinations(sorted(B - R), k-m):
                initial = frozenset(S.union(extra))
                assert initial.isdisjoint(fort) and initial not in blue
                blue.add(initial)

    assert cascade
    check_levels(a, b, k, counts)
    bound = sum(c * comb(b-m, k-m) for m, c in enumerate(counts))
    assert len(blue) >= bound >= comb(a+b-k, k)
    return len(blue), bound, comb(a+b-k, k)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    constants()
    two_cliques()
    actual, lower, target = example()
    print("Exact constants and the two-clique checks passed.")
    print(f"Distinct sets {actual} >= sum in (1) {lower} >= stronger target {target}.")
