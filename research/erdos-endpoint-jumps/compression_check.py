"""Exact examples for the weighted replacement lemma and the size bound."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, prod
from random import Random


def value(edges, x):
    return sum(prod(x[i] for i in e) for e in edges)


def test(edges, r, x, known=False):
    n = len(x)
    assert sum(x) == 1 and min(x) >= 0
    assert all(len(set(e)) == len(e) == r for e in edges)
    terms = {e: prod(x[i] for i in e) for e in edges}
    h = sum(terms.values())
    deriv = [sum(prod(x[u] for u in e if u != i)
                 for e in edges if i in e) for i in range(n)]
    assert sum(x[i]*deriv[i] for i in range(n)) == r*h
    outcomes = []
    covered = set()
    for e, me in terms.items():
        if me == 0:
            continue
        covered.update(e)
        inv = [1/deriv[i] if i in e else Q(0) for i in range(n)]
        total = sum(inv)
        outcomes.append((me*total, [w/total for w in inv]))
    for i in set(range(n)) - covered:
        outcomes.append((x[i], [Q(i == j) for j in range(n)]))

    assert all(p >= 0 and sum(y) == 1 and min(y) >= 0 for p, y in outcomes)
    assert sum(p for p, y in outcomes) == 1
    assert x == [sum(p*y[i] for p, y in outcomes) for i in range(n)]
    expected = sum(p*value(edges, y) for p, y in outcomes)
    reweighted = value(edges, [t*d for t, d in zip(x, deriv)])
    assert h**(r+1) <= expected * reweighted
    if known:
        assert reweighted <= h**r and expected >= h


def labels():
    """Test the case analysis for odd cyclic groups up to order 25."""
    for order in range(1, 26, 2):
        for k in (2, 3, 4):
            for s in combinations(range(order), k):
                if any((-a-b) % order not in s for a, b in combinations(s, 2)):
                    continue
                assert k < 4
                arcs = {(a, (-2*a) % order) for a in s
                        if (3*a) % order and (-2*a) % order in s}
                if k == 2:
                    assert len(arcs) == 1
                elif sum(s) % order == 0:
                    assert not arcs
                else:
                    assert len(arcs) == 3
                if arcs:
                    assert all((3*a) % order for a in s)


def check():
    labels()
    rng = Random(1075)
    count = 0
    for r in range(2, 6):
        n = 2*r + 1
        parts = [range(i, i+2) for i in range(0, 2*r, 2)]
        for variant in range(4):
            if variant == 0:
                edges = set()
            elif variant == 1:
                edges = set(product(*parts))
            elif variant == 2:
                edges = {e for e in product(*parts) if rng.randrange(3)}
            else:
                edges = {e for e in combinations(range(n), r) if rng.randrange(7) == 0}
            for rep in range(10):
                weights = [rng.randrange(1, 9) if rep == 0 else rng.randrange(5)
                           for _ in range(n)]
                if rep == 1:
                    weights = [int(i == n-1) for i in range(n)]
                assert sum(weights)
                test(edges, r, [Q(w, sum(weights)) for w in weights], variant < 3)
                count += 1

    assert 1 + comb(18, 3) + (3+18)*comb(18, 2) == 4030 < 2**12
    assert 3*4030 < 2**14
    assert 12 + 14*(2*18 + 3) == 558
    assert 559*3**18 < 2**38
    print(f"Checked {count} replacement examples and checked label patterns and coefficient bounds.")


if __name__ == "__main__":
    check()
