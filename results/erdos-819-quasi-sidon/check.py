"""Finite checks for the repeated-period construction. Run with Python 3."""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement
from math import comb, isqrt

w, q = F(143, 125), F(347, 500)
c = 3 * w - q
r = c - 2 * w**2
assert 1 < w < 2 and 0 < q < 1 and 0 < 2 * r < 1
assert c > 2 * w and c + w < 4 * w**2
bound = F(1, 2) - (2 * (w - 1)**2 + q**3 / 6 + r**2) / (4 * w**2)
assert bound == F(234915353489, 490776000000) > F(478661, 1000000)


def check_lift(X, M, h):
    Y = {x for x in X if x <= h}
    B = X | {M + x for x in Y}
    b, j = len(B), len(Y)
    S = {a + b for a in B for b in B}
    D = {a - b for a in B for b in B}
    assert len(S) == comb(b + 1, 2) - comb(j, 2)
    assert len(D) == b*b - b - 2*j - j*(j - 1) + 2*(j > 0) + 1
    return B, S, D


def small_moduli():
    count = 0
    for M in range(2, 18):
        for size in range(1, isqrt(M) + 2):
            for X in combinations(range(1, M + 1), size):
                residues = {(x + y) % M for x, y in combinations_with_replacement(X, 2)}
                if len(residues) == comb(size + 1, 2):
                    for h in range(M):
                        check_lift(set(X), M, h)
                        count += 1
    return count


def reflected(p):
    M = p * (p - 1)
    g = next(a for a in range(2, p) if len({pow(a, i, p) for i in range(p-1)}) == p - 1)
    X = {x for x in range(1, M + 1) if x % p == pow(g, x, p)}
    assert len(X) == p - 1
    B, S, D = check_lift(X, M, int((w - 1) * M))
    N = int(4 * w**2 * M)
    H = range(int((c - F(1, 50)) * M) + 1, int((c + F(1, 50)) * M) + 1)
    overlaps = 0
    for T in H:
        assert 2 * w * M < T and T + w * M <= N
        A = B | {T - x for x in B}
        assert len(A) == 2 * len(B) and min(A) >= 1 and max(A) <= N
        direct = {x + y for x in A for y in A if x + y <= N}
        common = len(S & {T + d for d in D})
        overflow = sum(s < 2 * T - N for s in S)
        assert len(direct) == 2 * len(S) + len(D) - 2 * common - overflow
        overlaps += common
    # Count the whole averaging strip a second way, without forming sumsets.
    witnesses = sum(a + b - u + v in H for a, b in combinations_with_replacement(B, 2)
                    for u in B for v in B)
    assert overlaps <= witnesses
    return len(H)


if __name__ == "__main__":
    print("rational bound", bound)
    print("cyclic lifts", small_moduli())
    print("reflections", sum(map(reflected, [7, 11, 13, 17, 19, 23, 29, 31, 37, 41])))
