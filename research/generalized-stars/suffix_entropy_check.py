"""Exact conditional entropy examples for suffix-entropy.md. Python 3.10+."""

from functools import reduce
from itertools import combinations, combinations_with_replacement, product
from math import prod
from operator import or_

from chains_check import tree
from large_check import estimates


def entropy_tests():
    """Each coordinate observes a subset of five independent fair bits."""
    count = 0
    for h, a, b in ((4, 1, 1), (4, 2, 1), (4, 1, 2)):
        # n = 2**h, A = 2**a, B = 2**b. Entropies are measured in bits.
        delta = h-a-b
        safe = [v for v in range(32) if a+b < v.bit_count() <= h]
        for m in range(2, 6):
            for U in combinations_with_replacement(safe, m):
                loss = m*h - reduce(or_, U).bit_count()
                for g in range(1, m):
                    for Y in combinations(range(m), g):
                        known = reduce(or_, (U[i] for i in Y))
                        if all((U[x] & ~known).bit_count() > b
                               for x in range(m) if x not in Y):
                            break
                    else:
                        # No smaller safe suffix. Check both inequalities of (1)'s proof.
                        lower = g*(h-b)+(m-g-1)*min(g*delta, a)
                        assert g*loss >= lower >= min(g*m*delta, g*delta+(m-1)*a)
                        count += 1
    return count


def strict_tests():
    count = 0
    for k, g, pad in product(range(2, 6), range(1, 5), (1, 4)):
        x = 8
        m = ((k-1)*g+1)*(g+1)+pad
        r, n = 2*m-1, x**((g+1)**(k-1)+1)
        levels = [m-1+j*g for j in range(k)]
        d = [1]*(r-1)
        for j, i in enumerate(levels[:-1]):
            d[i-1] = x**(g*(g+1)**j)
        d[levels[-1]-1] = x
        assert 2*r <= n and prod(d) < n
        answer = n**(r-m)*prod(d)**m
        assert answer*x**m == n**r
        for j, i in enumerate(levels):
            Q = prod(d[i-1:])
            assert Q*x**((g+1)**j) == n
            assert n**i*Q**(r-i) <= answer
            if j < k-1:
                assert Q**g*d[i-1] == n**g
        assert tree(n, d)[0] > answer
        assert estimates(n, d)[1] == answer*x**(m-4)
        count += 1
    return count


if __name__ == "__main__":
    print("Conditional entropy tests", entropy_tests())
    print("Strict gains", strict_tests())
