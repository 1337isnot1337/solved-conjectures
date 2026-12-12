"""Exact arithmetic checks for the intermediate unavoidability interval."""

from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations
from math import lcm
from random import Random


def bounds(n):
    b = 3 if n <= 10 else 4
    U, P = Q(1, n), Q(1, n)+Q(1, 6)
    assert 2*b <= n-3 and n-b >= 6
    assert Q(6*n, n+6) <= b+1
    count = 0
    for M in range(4, n+1):
        L = M*U
        for k in range(max(0, b+M-n), min(M, b)+1):
            if k > (1 if L <= Q(2, 3) else 2) and k != b+M-n:
                continue
            for j in range(M-k+1):
                if j*P >= L:
                    continue
                A = L-j*P
                if k == 1 and M in (4, 5):
                    assert n-M-b+1 >= 2
                    A -= Q(1, 3)
                    if A <= 0:
                        continue
                c = M-k-j
                assert c >= 3, (n, M, k, j)
                caps = {3: Q(1, 3), 4: Q(1, 2), 5: Q(5, 6)}
                assert A <= caps.get(c, 1), (n, M, k, j, A)
                count += 1
    return count


def heavy(q):
    N, T, t = q-2, Q(1, q), Q(1, q-1)
    U = Q(1, N)
    P = U+Q(1, 6)
    b = 2 if N == 7 else (3 if N <= 10 else 4)
    assert Q(3, q) <= min(P+U-t, Q(1, 3)) and 2*t <= Q(1, 3)
    assert 6*t-Q(1, 3) <= Q(1, 3) and 5*t-Q(1, 3) <= P
    assert N-3-(Q(1, 3)-T)/T >= (3 if q == 14 else 2)
    assert Q(1, 3)-T <= (2 if q == 14 else 1)*P
    L = Q(2, 3)-2*T
    assert L <= (3 if q == 14 else 2)*P and L-P <= Q(1, 3)
    if q <= 11:
        assert N-2-L/U > 2 and 5*t-Q(1, 3) <= P
    for k in (1, 2):
        assert Q(q, 3)-k >= (1 if q <= 11 else 2)
        assert b-k >= (2 if q == 14 else 1)
        for M in range(5, N-k+1):
            budget = min(L, (M+k)*t-Q(1, 3))
            for j in range(M+1):
                if j*P >= budget:
                    continue
                c = min(M-1, N-b)-j
                assert c >= 3
                if c == 3:
                    assert j and L-j*P <= Q(1, 3)


def sample(q, delta, terms):
    points = [1 << j for j in range(q+1)]
    V = sum(points)
    lo, mid, hi = (Q(1, i) for i in (q, q-1, q-2))
    h = 2 if delta <= hi-mid else 3
    T = max(lo, min(mid, hi-delta))
    N, H = q+1-h, Q(1, 2)+delta
    b = 2 if N == 7 else (3 if N <= 10 else 4)
    U = Q(1, N)
    s = U-T
    p = Q(1, 7) if N == 7 else Q(1, 6)
    rates = ([0, 0] if h == 2 else [0, s, 0])+[p]+[0]*(b-1)
    rates += [Q(1, 3)-p-U+delta-s]+[0]*(N-b-4)+[Q(1, 6), s, 0]
    if N == 6:
        rates = rates[:h]+[Q(1, 6)+delta-s, 0, 0, Q(1, 6), s, 0]
    assert min(rates) >= 0 and sum(rates) == H-T

    @cache
    def w(S):
        return sum(a*max(0, (S & A).bit_count()-d) for A, d, a in terms)

    base = lcm(6, H.denominator, T.denominator, U.denominator)
    unit = lcm(7, base)*w(V)

    def cost(x, A):
        return lcm(7, base)*(w(A+x)-w(A))

    if any(cost(x, V-x) > H*unit for x in points):
        return

    # Directly find any order with the four groups of bounds.
    def orders():
        P = int(unit*(U+Q(1, 6)))
        D = int(unit*(U+p+Q(1, 6)))
        J = int(unit*(U+p))
        for Z in combinations(points, h):
            left = [x for x in points if x not in Z]
            A = sum(Z)
            if any(cost(x, A) > (Q(1, 2)-p)*unit for x in left):
                continue
            must = [x for x in left if cost(x, A) > P]
            if len(must) > b:
                continue
            for z in Z:
                if h == 3 and any(2*cost(y, z) > unit for y in Z if y != z):
                    continue
                first = [z]+[y for y in Z if y != z]
                tails = [x for x in left if cost(x, A) <= U*unit and
                         (h == 2 or cost(x, z) <= T*unit)]
                for pair in combinations(tails, 2):
                    if any(2*cost(x, V-sum(pair)) > unit for x in pair):
                        continue
                    for u in left:
                        if u in pair or cost(u, A) > (U+s)*unit:
                            continue
                        if h == 3 and cost(u, z) > U*unit:
                            continue
                        Y = [u, *pair]
                        if any(cost(x, V-sum(Y)) > (Q(1, 3)+s*(x == u and N == 6))*unit for x in Y):
                            continue
                        if N == 6:
                            yield first+[x for x in left if x not in Y]+Y
                            continue
                        other = [x for x in left if x not in must+Y]
                        for more in combinations(other, b-len(must)):
                            B = must+list(more)
                            X = [x for x in other if x not in B]
                            F = A+sum(B)
                            if all(cost(y, F) <= J+s*unit*(y == u and N != 7) for y in Y) and all(
                                    cost(x, F) <= D for x in X):
                                yield first+B+X+Y

    order = next(orders(), None)
    assert order and sorted(order) == points, (q, delta, terms)
    prefix = 0
    for i in range(q+1):
        charge = 0
        for j in range(i, q+1):
            charge += rates[j]
            assert cost(order[j], prefix) <= (H-charge)*unit
        prefix += order[i]
    return h


def eight():
    P, D = Q(7, 24), Q(11, 24)
    assert 3*P-Q(2, 3) > Q(1, 8)
    assert Q(5, 8)-Q(1, 3) == P
    assert Q(9, 10)-3*P == Q(1, 40)
    assert 2*D > Q(9, 10)
    for M in (4, 5, 6):
        budget = Q(M, 8)
        count = min(M, 5)
        for j in range(count+1):
            if j*P < budget:
                c = count-j
                assert c >= 3
                assert budget-j*P <= {3: Q(1, 3), 4: Q(1, 2), 5: Q(5, 6)}[c]
    assert Q(9, 10)-2*P <= Q(1, 3) and Q(9, 10)-P <= Q(2, 3)


def main():
    eight()
    rng = Random(1815)
    counts = Counter()
    print("Candidate counts", [bounds(n) for n in range(9, 14)])
    for q in range(7, 15):
        if q >= 10:
            heavy(q)
        V = (1 << (q+1))-1
        first = Q(1, q-2)-Q(1, q-1)
        second = Q(1, q-2)-Q(1, q)
        values = [Q(0), first/2, first]
        if q >= 8:
            values += [(first+second)/2, second, Q(1, 2)]
        for delta in values:
            profiles = [[(V, d, 1)] for d in range(q)]
            profiles += [[((1 << (q-1))-1, d, 1)] for d in (0, 1, 2)]
            profiles += [[(7, 2, 1), (56, 2, 1)], [(3, 1, 3), (28, 2, 2), (96, 1, 2)]]
            for _ in range(30):
                terms = []
                for _ in range(rng.randint(2, 8)):
                    m = rng.choice((1, 2, 3, q//2, q))
                    A = sum(1 << i for i in rng.sample(range(q+1), m))
                    terms.append((A, rng.randrange(m), rng.randint(1, 30)))
                profiles.append(terms)
            for terms in profiles:
                h = sample(q, delta, terms)
                if h:
                    counts[q, h] += 1
    print("Orders", sum(counts.values()), dict(sorted(counts.items())))


if __name__ == "__main__":
    main()
