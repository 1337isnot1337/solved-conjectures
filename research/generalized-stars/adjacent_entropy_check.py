"""Exhaustive arrow accounting and numerical tests for adjacent-entropy.md."""

from fractions import Fraction
from itertools import product


def order_score(f):
    """Best pair (all charges + forward charges, forward charges) via subsets."""
    m = len(f)
    incoming = [sum(1 << y for y, z in enumerate(f) if z == x) for x in range(m)]
    score = [(0, 0)]
    for mask in range(1, 1 << m):
        best = (0, 0)
        for x in range(m):
            if not (mask >> x & 1):
                continue
            seen = mask ^ (1 << x)
            p, q = score[seen]
            if incoming[x] & seen:
                best = max(best, (p+2, q+1))
            elif seen >> f[x] & 1:
                best = max(best, (p+1, q))
            else:
                best = max(best, (p, q))
        score.append(best)
    return score[-1]


def graph_tests(m):
    count = 0
    for f in product(*[[y for y in range(m) if y != x] for x in range(m)]):
        total, forward = order_score(f)
        if all(f[f[x]] == x for x in range(m)):
            assert total == m and 2*forward == m
        else:
            assert total >= m+1 and forward >= 2
        count += 1
    return count


def degree_tests():
    count = 0
    for a, c, A, B in product(range(1, 13), range(1, 13), (2, 3, 5, 11), (2, 3, 5, 11)):
        r, m, D = a+c+1, c+1, A*B
        s = min(a+2, m)
        for n in {D+1, A*D, A*D+1, D**4}:
            if n < 2*r:
                continue
            G = max(n**(r-s)*D**s, n**(a+1)*B**c, n**c*D**a*A)
            old = n**(r-2)*B**2
            extra = old*Fraction(A)**(3-m)
            if m % 2 == 0:
                extra = max(extra, n**(r-m//2)*B**(m//2))
            if m >= 5:
                assert extra < old
            if m <= 3 or n <= A*D:
                assert extra <= G
            if c == a+1:
                assert n**c*D**(a-1)*B**2 <= max(G, extra)
            count += 1
    return count


if __name__ == "__main__":
    print("Loopless maps", sum(graph_tests(m) for m in range(2, 7)))
    print("Numerical comparisons", degree_tests())
    for a in range(3, 33):
        x = 8
        n, D, c, r = x**3, x**2, a+1, 2*a+2
        assert n >= 2*r
        G = max(n**(r-a-2)*D**(a+2), n**(a+1)*x**c, n**c*D**a*x)
        assert n**(r-2)*x**2 == G*x**(a-2)
    print("Strict gains", 30)
