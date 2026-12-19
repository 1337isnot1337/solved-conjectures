"""Exact finite tests for bounded-exceptions.md. No third-party dependencies."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import comb, isqrt


def pairs(A, B):
    return Counter(a+b for a in A for b in B)


def sq(w):
    return sum(x*x for x in w.values())


def sidon(A):
    return len({b-a for a, b in combinations(sorted(A), 2)}) == len(A)*(len(A)-1)//2


def discrepancy(A, n, q):
    """All endpoint conventions. Check all intervals with grid endpoints."""
    prev = 0
    value = 0
    low = high = 0
    for x in sorted(A):
        value -= x-prev
        low = min(low, value)
        value += q
        high = max(high, value)
        prev = x
    low = min(low, value-(n-prev))
    d = Q(high-low, n)
    points = sorted(set(A) | {0, n})
    direct = max(abs(Q(sum(i < a <= j for a in A), q)-Q(j-i, n))
                 for i in range(n+1) for j in range(i, n+1))
    assert direct <= d
    assert all(abs(Q(sum(i <= a <= j for a in A), q)-Q(j-i, n)) <= d
               for i in points for j in points if i <= j)
    return d


def tent(x):
    return max(Q(0), 1-abs(x-1))


def density(x):
    return sum((-1)**j*comb(4, j)*max(0, x-j)**3 for j in range(5))/Q(6)


def check(n, B, L, t, T, V, all_counts, D):
    q = isqrt(n)
    assert q*q == n
    h, m = Q(1, L), len(T)
    assert m and all(t <= Q(s, n) <= t+h for s in T)
    a1, a2, a3, a4 = (Q(len(A), q) for A in B)
    P, W = Counter(), Counter()
    for j in range(1, L+1):
        X = [x for x in B[1] if (j-1)*n < x*L <= j*n]
        b = Q(len(X), q)
        w = pairs(T, [-x for x in X])
        assert sum(w.values()) == m*len(X)
        assert sq(w) <= m*len(X)+m*(m-1)
        v = Counter()
        for y, c in w.items():
            for x in B[0]:
                v[y-x] += c
        assert sq(v) <= sum(w.values())**2 + len(B[0])*sq(w)
        lo, hi = n*(t-j*h-1), n*(t+h-(j-1)*h)
        J = range(-((-lo.numerator)//lo.denominator), hi.numerator//hi.denominator+1)
        assert all(z in J for z in v)
        assert Q(sum(v.values()), m*n) == a1*b
        left = sum((Q(v[z], m)-b)**2 for z in J)/n
        assert left <= b*b*(2*h+Q(1, n)+2*max(0, 1-a1))+a1*b/m+a1/q
        P.update(v)
        for z in J:
            W[z] += b
    assert sum(P[z]*c for z, c in V.items()) == sum(all_counts[s] for s in T)
    Z = set(P) | set(W) | set(V)
    assert all(abs(W[z]-tent(t-Q(z, n))) <= D[1]+3*h for z in Z)
    integral = sum(c*tent(t-Q(z, n)) for z, c in V.items())/n
    assert abs(integral-density(t)) <= a3*D[3]+D[2]
    assert all(abs(density(Q(s, n))-density(t)) <= h for s in T)


def main():
    # Prefixes of short rulers and their reflected and translated copies.
    sets = [(9, (1, 2, 5, 7)),
            (16, (1, 2, 5, 10, 12)),
            (25, (1, 2, 5, 11, 13, 18)),
            (36, (1, 2, 5, 11, 19, 24, 26))]
    count = 0
    for n, A in sets:
        base = (A, tuple(n+1-x for x in A),
                tuple(x+1 for x in A[:-1]), A[1:])
        assert all(sidon(X) and min(X) >= 1 and max(X) <= n for X in base)
        disc = {X: discrepancy(X, n, isqrt(n)) for X in base}
        for B in (base, base[::-1], (A,)*4, (A, A, A, base[1])):
            D = [disc[X] for X in B]
            U, V = pairs(*B[:2]), pairs(*B[2:])
            assert sq(V) <= 2*len(B[2])*len(B[3])
            counts = Counter()
            for i, u in U.items():
                for j, v in V.items():
                    counts[i+j] += u*v
            for L in (1, 3, 5):
                for k in range(4*L):
                    t = Q(k, L)
                    block = [s for s in range(4*n+1) if k*n <= s*L <= (k+1)*n]
                    for T in (block, block[::2]):
                        if T:
                            check(n, B, L, t, T, V, counts, D)
                            count += 1
    print("Exact target-bin checks:", count)


if __name__ == "__main__":
    main()
