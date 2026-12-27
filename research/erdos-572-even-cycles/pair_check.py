"""Necessary leading exponents for first-coordinate quadrangle lifts.

Uses only integer arithmetic.  Each rejected pair has a single nonzero
polarized path moment.  See medium.md for the coefficient formulas.
"""

from functools import lru_cache
from itertools import product
from math import comb


def solve(p, m):
    q = p**m
    L = (q - 1)//2
    d = (p - 1)//2
    P = [p**j for j in range(m)]

    def digits(a):
        return [(a//v) % p for v in P]

    def needs_test(a):
        w = digits(a)
        return max(w) > d + 1 or sum(i > d for i in w) >= 2

    def rotate(a, i):
        return a*p**i % (q-1)

    def canonical(a):
        return min(rotate(a, i) for i in range(m))

    @lru_cache(None)
    def choose(n, k):
        return comb(n, k) % p

    @lru_cache(None)
    def I(i, h):
        # Sum of tau^i (s^2/C)^h over all nonzero s.
        a, b = divmod(h, L)
        return ((-1)**(a % 2 + i) * (choose(b+L, i)-choose(b, i))
                - (-1)**(a % 2) * (b == 0)) % p

    @lru_cache(None)
    def single(j, r):
        if r % 2:
            return 0
        h = r//2
        return (I(0, -h) + I(j, h) - I(j, -h)) % p

    @lru_cache(300000)
    def pair(j, k, r, l):
        # The caller only uses even r+l and j+k <= q-1.
        h = (r+l)//2
        a = (I(0, -h)
             + I(j, r-h)-I(j, -h) + I(k, l-h)-I(k, -h)
             + I(j+k, h)-I(j+k, r-h)-I(j+k, l-h)+I(j+k, -h)
             + single(j, r)*single(k, l)) % p
        # Ignore the factor -4 / 2^(j+k) common to the entire second moment.
        b = int(r % 2 == 1 and r+l == j+k and r != j)
        return a, b

    def splits(n, K, carry_free):
        for j in range(max(1, K-n), min(n, K-1)+1):
            k = K-j
            if carry_free and not choose(K, j):
                continue
            a = choose(n, j)*choose(n, k) % p
            if a:
                yield j, k, a

    @lru_cache(None)
    def lists(n, direction, ordinary):
        if ordinary:
            totals = range(2*n-q+1, q, 2)
        else:
            ranges = [range(max(0, 2*x-p+1), min(2*x, p-1)+1)
                      for x in digits(n)]
            totals = (sum(i*v for i, v in zip(k, P)) for k in product(*ranges))
        rows = []
        for K in totals:
            if K < 2 or (direction and K % 2):
                continue
            row = tuple(splits(n, K, not ordinary))
            if row:
                rows.append(row)
        return sorted(rows, key=len)

    @lru_cache(None)
    def possible(n, A, ordinary=False):
        for X in lists(n, False, False):
            for Y in lists(A, True, ordinary):
                u = v = 0
                for j, k, b in X:
                    for r, l, c in Y:
                        e, h = pair(j, k, r, l)
                        u += b*c*e
                        v += b*c*h
                if u % p or v % p:
                    return False
        return True

    # Enumerate a single representative per simultaneous Frobenius orbit.
    # The x degree bound is m*d+1, improved to m*d for m=2.
    x_bound = m*d + int(m != 2)
    xs = [n for n in range(1, q-1) if needs_test(n)
          and sum(digits(n)) <= x_bound and n == canonical(n)]
    ys = [A for A in range(1, q-1) if needs_test(A)]
    print(f"q={q} x representatives={len(xs)} y candidates={len(ys)}", flush=True)
    for n in xs:
        left = [A for A in ys if possible(n, A)]
        # Every cyclic digit order can be used for the maximum y exponent.
        # In that order the exponent must exceed L and also survive ordinary
        # degree extraction. The other support terms cannot exceed the maximum.
        support = set(range(1, q-1))
        allowed = []
        for i in range(m):
            D = {rotate(A, i) for A in left if rotate(A, i) > L}
            N = rotate(n, i)
            allowed.append({a for a in D if possible(N, a, True)})
        while support:
            size = len(support)
            for i, maxima in enumerate(allowed):
                ceiling = max(maxima & {rotate(a, i) for a in support}, default=0)
                support = {a for a in support if rotate(a, i) <= ceiling}
            if len(support) == size:
                break
        if support:
            print(f"  survivor n={n} y={left} active={sorted(support)}", flush=True)
        elif left:
            print(f"  n={n} y={left} excluded by cyclic maxima", flush=True)
    print(f"q={q} done", flush=True)


if __name__ == "__main__":
    for prime, degree in ((5, 2), (7, 2), (3, 4), (5, 3),
                          (11, 2), (13, 2), (3, 5)):
        solve(prime, degree)
