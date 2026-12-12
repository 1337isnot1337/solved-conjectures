"""Exact finite checks for rational-composition.md, using only Python."""
from functools import lru_cache
from fractions import Fraction as Q
from itertools import combinations
from math import comb, factorial


def multiply(u, v, bound):
    return [sum(u[j] * v[n-j] for j in range(max(0, n+1-len(v)), min(n+1, len(u))))
            for n in range(bound+1)]


def direct(h, points):
    # h(1/z) = H(z)/z, with H(0) = 1. Use the basis x^(p-j) / D(x).
    p = len(points)
    denominator = [1]
    for a in points:
        term = h.copy()
        term[1] -= a
        denominator = multiply(denominator, term, p)
    reciprocal = [Q(1)]
    for n in range(1, p+1):
        reciprocal.append(-sum(denominator[j]*reciprocal[n-j] for j in range(1, n+1)))
    rows = {}
    for j in range(p, 0, -1):
        row = [0]*j + reciprocal[:p+2-j]
        assert row[j] == 1
        for k in range(j+1, p+1):
            row = [a-row[k]*b for a, b in zip(row, rows[k])]
        assert row[1:p+1] == [int(j == k) for k in range(1, p+1)]
        rows[j] = row
        reciprocal = multiply(reciprocal, h, p)
    return [-rows[k][-1] for k in range(1, p+1)]


def polarized(h, points):
    p = len(points)

    @lru_cache(None)
    def moment(indices):
        polynomial = [1]
        for i in indices:
            term = h.copy()
            term[1] -= points[i]
            polynomial = multiply(polynomial, term, len(indices))
        return polynomial[len(indices)]

    @lru_cache(None)
    def weighted_cycles(k, indices):
        if not indices:
            return Q(1)
        total = 0
        # Single out the cycle of the first index.
        for j in range(len(indices)):
            for others in combinations(indices[1:], j):
                block = (indices[0],) + others
                rest = tuple(i for i in indices if i not in block)
                total += k * factorial(j) * moment(block) * weighted_cycles(k, rest)
        return total

    result = []
    for k in range(1, p+1):
        ell = p+1-k
        total = sum(weighted_cycles(k, subset) for subset in combinations(range(p), ell))
        result.append(total/(comb(p, ell)*factorial(ell)))
    return result


def check():
    count = 0
    rows = 0
    for p in range(1, 8):
        # First case is Koebe, second is the opposite endpoint.
        # For the remaining h the perturbation of w has Lipschitz constant < 1
        # on the exterior disk, and the listed points are in the omitted disk.
        tests = [
            ([1, 0, 1], [2]*p),
            ([1, 0, 1], [-2]*p),
            ([1, 0, 1], [(-1)**j * 2 for j in range(p)]),
            ([1, 0, Q(1, 4), -Q(1, 8)], [Q(2*j+1-p, 2*p) for j in range(p)]),
            ([1, 0, -Q(1, 9), Q(1, 8), Q(1, 14)], [Q(j % 4 - 2, 5) for j in range(p)]),
        ]
        for case, (h, points) in enumerate(tests):
            d = direct(h, points)
            assert d == polarized(h, points), (p, case, d)
            for k, value in enumerate(d, 1):
                ell = p+1-k
                weight = Q(k, p+1)*comb(2*p+2, ell)
                assert abs(value) <= weight
                if case < 2:
                    assert value == weight * ((-1)**ell if case == 0 else 1)
                count += 1
            rows += 1
    print(f"Matched {count} multipliers for {rows} configurations through degree 7.")


if __name__ == "__main__":
    check()
