"""Finite integer checks for the chain transfer in the Erdős matching problem."""

from itertools import combinations
from math import comb


def require(truth, *args):
    if not truth:
        raise ArithmeticError(args)


def bound(n, r, p):
    return max(comb(p*r - 1, r), comb(n, r) - comb(n - p + 1, r))


def survivors(d, r, tests):
    # Count by the number chosen from each interval between successive cores.
    row = [1] + [0]*r
    last = 0
    for m, t in tests + [(d, r+1)]:
        row = [sum(row[j]*comb(m-last, i-j) for j in range(i+1))
               if i < t else 0 for i in range(r+1)]
        last = m
    return row


def transfer(n, r, p, earlier, t, k):
    S, c, tests = 0, p-1, []
    for u, b in earlier:
        S += u*b
        c -= b
        tests.append((S+u-1, u))
    params = n, r, p, earlier, t, k
    sizes = []
    previous = None
    for a in range(c+1):
        A = S+(a+1)*t-1
        W = S+a*t+(c-a+1)*k-1
        B, C = W-A, n-W
        current = tests+[(A, t), (W, k)]
        size = comb(n, r)-survivors(n, r, current)[r]
        require(size <= bound(n, r, p), params, a)
        if n <= 14:
            direct = sum(any(edge[u-1] <= m for m, u in current)
                         for edge in combinations(range(1, n+1), r))
            require(size == direct, params, a)
        if previous:
            g, l = previous
            require(size-sizes[-1] == g-l, params, a)
        sizes.append(size)
        if a == c:
            break
        rows = [survivors(A+x, t-1, tests) for x in range(t+1)]
        gain = sum(rows[x][t-1]*comb(B-x-1, i)*comb(C, r-t-i)
                   for x in range(t) for i in range(k-t))
        loss = sum(rows[t][j]*comb(B-t-h-1, k-1-j)*comb(C+h, r-k)
                   for h in range(k-t) for j in range(t))
        require(loss > 0, params, a)
        if previous:
            require(gain*l >= loss*g, params, a)
        previous = gain, loss
    require(max(sizes) == max(sizes[0], sizes[-1]), params)
    return len(sizes)


def two_cores(n, r, p):
    # Up to permutation, the sizes and the intersection determine the pair.
    edges = [sum(1 << x for x in e) for e in combinations(range(n), r)]
    tests = 0
    for t in range(1, r+1):
        for k in range(t, r+1):
            for u in range(t, p*t):
                for v in range(k, p*k):
                    for i in range(max(0, u+v-n), min(u, v)+1):
                        U = (1 << u)-1
                        V = ((1 << v)-1) << (u-i)
                        F = [e for e in edges if (e & U).bit_count() >= t
                             or (e & V).bit_count() >= k]
                        a, b = u//t, v//k
                        predicted = a+b >= p and u+v-i >= a*t+(p-a)*k
                        reach = {0}
                        for _ in range(p):
                            reach = {x | e for x in reach for e in F if not x & e}
                        require(predicted == bool(reach), n, r, p, t, k, u, v, i)
                        require(predicted or len(F) <= bound(n, r, p), F)
                        tests += 1
    return tests


if __name__ == "__main__":
    cases = sizes = 0
    for r, p in [(3, 3), (3, 4), (4, 3), (5, 6), (8, 11)]:
        for n in (r*p, r*p + p//2, r*p + p + 2):
            for t, k in combinations(range(1, r+1), 2):
                for length in range(min(2, t-1, p-2)+1):
                    for indices in combinations(range(1, t), length):
                        earlier = [(u, 1) for u in indices]
                        sizes += transfer(n, r, p, earlier, t, k)
                        cases += 1
    pairs = sum(two_cores(*params) for params in [(6, 2, 3), (7, 3, 2), (9, 3, 3)])
    print(cases, "transfers,", sizes, "sizes,", pairs, "two-core pairs passed")
