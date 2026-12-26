"""Finite checks of the construction in common-index.md. Python 3.10+."""

from itertools import combinations, permutations, product
from math import prod

from examples import bound


def construction():
    """Try every order for small degree lists and each admissible b."""
    cases = orders = 0
    for r in range(2, 8):
        for d in product((1, 2), repeat=r-1):
            n = max(2*r+1, 3*prod(d)-1)
            for b in range(1, r):
                c = r-b
                if prod(d[c-1:b]) == 1:
                    continue
                D = prod(d[:b])
                sizes = [prod(d[min(l, c)-1:b]) for l in range(1, b+2)]
                exact = n**(c-1)*(n//D)*prod(sizes)
                term = n**c*prod(d[c-1:b])**b*prod(d[i]**i for i in range(c-1))
                assert 2*exact >= term and (n//D)*max(sizes) <= n
                cases += 1
                for order in permutations(range(r)):
                    h = next(j for j, x in enumerate(order, 1) if x <= b)
                    i = next(k for k in range(h, b+1) if d[k-1] > 1)
                    assert any(x <= b and sizes[x] <= prod(d[i-1:j-1])
                               for j, x in enumerate(order[b:], b+1))
                    orders += 1
    return cases, orders


def two_splits(n, a, b, c, A, B):
    r, D = b+c, A*B
    s, t = min(b+1, r-a), min(a+1, b-a)
    return max(n**(r-s)*D**s, n**b*B**c, n**(r-a-1)*D**(a+1-t)*A**t)


def comparison():
    count = 0
    for r in range(3, 9):
        for a, b in combinations(range(1, r), 2):
            for A, B in product((2, 7, 23), repeat=2):
                d = [1]*(r-1)
                d[a-1], d[b-1] = A, B
                for n in (max(2*r, A*B+1), 10**6):
                    assert two_splits(n, a, b, r-b, A, B) == bound(r, n, d)
                    count += 1
    return count


def examples():
    count = 0
    x = 2
    for g in range(1, 9):
        q = g+2
        A, B, n = x, x**(g*q), x**(1+(g+1)*q)
        for z in range(g):
            for a in (2+z*(g+3), 7+z*(g+3)):
                b = a+g
                c = b-z
                assert 2*(b+c) <= n and a < c <= b
                T = n**c*(A*B)**(a-1)*B**(g+1)
                assert T == x*two_splits(n, a, b, c, A, B)
                count += 1
    return count


if __name__ == "__main__":
    print("Constructions and orders", construction())
    print("Two-split formula comparisons", comparison())
    print("Strict gains", examples())
