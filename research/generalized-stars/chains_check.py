"""Finite regression checks for chains.md. Run with Python 3.10+."""

from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import comb, prod

from large_check import estimates


def tree(n, d):
    """Return the recursive upper bound and costs of both endpoint choices."""
    r = len(d) + 1
    i = [j for j, x in enumerate(d, 1) if x > 1]

    @cache
    def visit(l, u, mode):
        splits = [j for j in i if l < j < u]
        pivots = {"min": splits, "first": splits[:1], "last": splits[-1:]}[mode]
        D = prod(d[l:u-1])
        costs = []
        for h in pivots:
            p = min(h-l+1, u-h)
            costs.append(max(visit(l, h, mode), visit(h, u, mode), n**(r-p)*D**p))
        return min(costs, default=0)

    return tuple(visit(0, r, mode) for mode in ("min", "first", "last"))


def endpoint_tests():
    count = 0
    for r in range(2, 9):
        for d in product((1, 2, 3), repeat=r-1):
            if max(d) == 1:
                continue
            i = [0] + [j for j, x in enumerate(d, 1) if x > 1] + [r]
            for n in {max(2*r, prod(d)+1), 8192}:
                best, first, last = tree(n, d)
                left, right, pre, suf = [], [], [], []
                for l, h, u in zip(i, i[1:], i[2:]):
                    P, Q = prod(d[:h]), prod(d[h-1:])
                    p, q = min(h+1, u-h), min(h-l+1, r-h)
                    left.append(n**(r-q)*Q**q)
                    right.append(n**(r-p)*P**p)
                    pre.append(n**(r-h-1)*P**(h+1))
                    suf.append(n**h*Q**(r-h))
                assert first == max(left) and last == max(right)
                assert max(pre+suf) <= best <= min(first, last)
                if all(u >= 2*h+1 for h, u in zip(i[1:], i[2:])):
                    assert best == max(pre)
                if all(r-l >= 2*(r-h)-1 for l, h in zip(i, i[1:-1])):
                    assert best == max(suf)
                count += 1
    return count


def interior_tests():
    count = 0
    for h, s, x in product(range(2, 6), (2, 3, 5), (3, 4)):
        q, r = 2**h, (2**h)*s
        n = x**(q+1)
        d = [1 if i % s else x for i in range(1, r)]
        best, first, last = tree(n, d)
        assert best == n**(r-s)*x**s
        assert min(first, last) > best
        assert estimates(n, d)[1] == best*x**(q*s-6)
        count += 1
    return count


def family_tests():
    """Test the extension count for all small union-closed families."""
    count = 0
    for r in range(2, 5):
        sets = range(1 << r)
        for code in range(1, 1 << len(sets), 2):
            F = {x for x in sets if code >> x & 1}
            if any(x | y not in F for x, y in combinations(F, 2)):
                continue
            for c in range(1, r):
                if any(x & y == x and x.bit_count() == c and y.bit_count() == c+1
                       for x in F for y in F):
                    continue
                for t in sets:
                    if t.bit_count() < c:
                        assert sum(t & x == t and (x ^ t).bit_count() == 1
                                   for x in F) <= c-t.bit_count()
                count += 1
    return count


if __name__ == "__main__":
    print("Degree and order comparisons", endpoint_tests())
    print("Interior pivot examples", interior_tests())
    print("Extension tests", family_tests())
    for c in range(2, 65):
        terms = [(c+1-j)*comb(2*c-1, j) for j in range(1, c+1)]
        r = c + sum(terms)
        assert sum(Fraction(v, r-j+1) for j, v in enumerate(terms, 1)) < 1
    print("Threshold checks", 63)
