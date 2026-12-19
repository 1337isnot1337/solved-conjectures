"""Check exponent arithmetic and small bucket rules, with no third-party packages."""

from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import ceil, comb, prod


def exponents():
    grid = set(F(i, 10000) for i in range(6001, 6667))
    grid.update(F(2, 3) - F(1, 10**i) for i in range(3, 16))
    rounds = 0
    for a in sorted(grid):
        eta = (2 - 3*a) / 100
        d, g = 1-a-8*eta, a+2*eta
        u, B = a-d+eta, ceil(2/eta)
        assert F(3, 5) < a < F(2, 3) and 0 < u < a < g
        assert d - (2*a-1) == 92*eta and g+d == 1-6*eta
        assert 1+d-g > 0 and u+d > a
        assert a-u+(B-1)*(a-g) == g-u+B*(a-g) < 0
        s2 = a-d+2*eta
        assert max(u, a-d) < s2 and g+s2 == 1-88*eta
        assert g+(1+d-g+eta)/2 == 1-5*eta/2
        assert g+d+eta < 1
        old = d
        while old <= a:
            s = a-old+2*eta
            new = old+(old-(2*a-1))/2
            assert 2*s+eta+new <= 1-41*eta
            assert 0 < s and a-new < a-old < s
            assert min(new, s+eta) >= eta
            assert 1-eta*ceil(3/eta) < 0
            old = new
            rounds += 1
    print("Rational exponents", len(grid), "higher layers", rounds)


def choices():
    # All seeds made of a map of four points to two buckets and four role
    # permutations. Compare the two-stage discard with explicit assignments.
    n, B, m = 4, 2, 2
    b = 2*B
    groups = tuple(product(range(b), range(m)))
    total = crowded = disabled = 0
    masks = [set(s) for k in range(5) for s in combinations(groups, k)]
    for bucket in product(range(m), repeat=n):
        at = [[x for x in range(n) if bucket[x] == z] for z in range(m)]
        for pi in product(permutations(range(m)), repeat=b):
            physical = [[(j, pi[j][z]) for j in range(b)] for z in range(m)]
            assert len(set(physical[0] + physical[1])) == b*m
            for forbidden in masks:
                assigned = {}
                bad1 = bad2 = 0
                for z in range(m):
                    live = [u for u in physical[z] if u not in forbidden]
                    if len(at[z]) > B:
                        bad1 += len(at[z])
                    elif b-len(live) >= B:
                        bad2 += len(at[z])
                    else:
                        for x, v in zip(at[z], live, strict=False):
                            assert pi[v[0]].index(v[1]) == bucket[x]
                            assigned[x] = v
                assert len(assigned) == len(set(assigned.values())) == n-bad1-bad2
                assert not set(assigned.values()) & forbidden
                total += 1
                crowded += bad1 > 0
                disabled += bad2 > 0
    assert crowded and disabled
    print("Seed and pin cases", total, "with overload", crowded, "with disabled buckets", disabled)


def certificates():
    # All distinct target sets of size <= 4 in one bucket on 25 identifiers.
    # Base-5 polynomials have degree <= 1. Use five arguments for four roles.
    q = 5
    poly = [[(x % q + (x//q)*z) % q for z in range(q)] for x in range(q*q)]
    bits = [tuple((x >> j) & 1 for j in range(5)) for x in range(q*q)]
    for x, y in product(range(q*q), repeat=2):
        compatible = any(a != b for a, b in zip(bits[x], bits[y]))
        assert compatible == (x != y)
    total = 0
    for k in range(5):
        for targets in combinations(range(q*q), k):
            hits = [{poly[x][z] for x in targets} for z in range(q)]
            for y in range(q*q):
                marked = sum(poly[y][z] in hits[z] for z in range(q))
                assert marked == q if y in targets else marked <= k
                total += 1
    print("Marking comparisons", total, "bit pairs", len(bits)**2)


def falling():
    # Exact forbidden role probability for distinct prescribed buckets.
    count = 0
    for m in range(1, 51):
        for h in range(m+1):
            for w in range(m+1):
                p = F(comb(h, w), comb(m, w))
                if w <= h:
                    assert p == prod(F(h-i, m-i) for i in range(w))
                assert p <= F(h, m)**w
                count += 1
    print("Hypergeometric bounds", count)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    exponents()
    choices()
    certificates()
    falling()
