"""Evaluate the star bounds and compare with a direct support enumeration."""

from itertools import combinations, combinations_with_replacement, product
from math import prod


def bound(r, n, d):
    """Formula (1) in small.md. Use one fewer entry in d than r."""
    best = 0
    for p in range(2, r+1):
        options = []
        for j in range(p, r+1):
            entries = []
            for k in range(p):
                s = j-p+k if k else 1
                C = prod(d[s-1:j-1])
                if C > 1:
                    entries.append((k, C))
            options.append(entries)
        for choices in product(*options):
            q = [min([n]+[C for k, C in choices if k <= i]) for i in range(p)]
            best = max(best, n**(r-p)*prod(q))
    return best


def short(n, a, b, c):
    terms = [0]
    if a > 1:
        terms.extend((n**2*a**2, n*(a*b*c)**3))
    if b > 1:
        terms.extend((n*(a*b)**3, n**2*(b*c)**2))
    if c > 1:
        terms.extend(((a*b*c)**4, n**3*c))
    if a > 1 and b > 1:
        terms.append(n**2*a*a*b)
    return min(n**4, max(terms))


def direct(r, n, d):
    """Independent search over all monotone support bounds from the thresholds."""
    steps = []
    for i, a in enumerate(d, 1):
        if a <= 1:
            continue
        D = 1
        for j in range(i+1, r+1):
            D *= d[j-2]
            steps.append((i, j, D))
    sizes = {n} | {D for i, j, D in steps if D < n}
    top = 0
    for p in range(2, r+1):
        tests = [[(sum(k <= i for k in B), D) for i, j, D in steps if j in B]
                 for B in combinations(range(1, r+1), p)]
        for seq in combinations_with_replacement(sorted(sizes, reverse=True), p):
            val = n**(r-p)*prod(seq)
            if val <= top:
                continue
            if all(any(seq[u] <= D for u, D in row) for row in tests):
                top = val
    return top


def polynomial_system(p, degrees):
    def word(coefficients):
        return tuple(sum(a*x**i for i, a in enumerate(coefficients)) % 5
                     for x in range(p))

    lists = [[word(A) for A in product(range(5), repeat=k+1)] for k in degrees]
    R = {tuple(zip(*layers)) for layers in product(*lists)}
    assert len(R) == 5**sum(k+1 for k in degrees)
    tests = 0
    for u in range(p):
        for S in combinations(range(p), u):
            for y in set(range(p))-set(S):
                fibers = {}
                for edge in R:
                    a = tuple(edge[i] for i in S)
                    fibers.setdefault(a, set()).add(edge[y])
                assert {len(v) for v in fibers.values()} == {5**sum(k >= u for k in degrees)}
                tests += 1
    return tests


if __name__ == "__main__":
    for r in (4, 5):
        count = 0
        for n in (7, 20, 101, 10007):
            for d in product((1, 2, 3), repeat=r-1):
                a = bound(r, n, d)
                assert a == direct(r, n, d), (n, d)
                if r == 4:
                    assert a == short(n, *d)
                count += 1
        print("Direct comparisons", r, count)
    print("Polynomial tests", sum(polynomial_system(p, ds) for p, ds in
                                  [(3, (0, 1, 1)), (4, (1, 2)), (5, (4,))]))
