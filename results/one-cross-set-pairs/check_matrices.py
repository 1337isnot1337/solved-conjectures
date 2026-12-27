"""Finite checks for the proof on 1-cross intersecting set pair systems.

Takes a system of five pairs and its products, up to 625 pairs, and the products
with the system of two pairs. For each one it tests the 1-cross condition, the
matrices C_r, the bound W(r) >= m^2/r, the gain on the two scales 3q and 4q, and
the chain of inequalities that gives m <= exp(sqrt(ab)). For systems with at most
25 pairs it also computes the ranks of all C_r exactly. The proof does not use
this script. Only the standard library is needed. A failed check raises
CheckFailed, also under python3 -O.
"""
from fractions import Fraction
from itertools import combinations, product
from math import log, sqrt


class CheckFailed(Exception):
    pass


def require(condition, *details):
    if not condition:
        raise CheckFailed(*details)


def five_pairs():
    """The five edges of a 5-cycle and suitable second sets of two points."""
    two = [frozenset(c) for c in combinations(range(5), 2)]
    A = [frozenset((i, (i + 1) % 5)) for i in range(5)]
    for B in product(two, repeat=5):
        if all(len(A[i] & B[j]) == (i != j) for i in range(5) for j in range(5)):
            return list(zip(A, B))
    raise CheckFailed("no system of five pairs")


def times(S, T):
    """Product system: a new copy of the points of T for every pair of S."""
    return [(frozenset([("s", x) for x in a] + [(i, x) for x in c]),
             frozenset([("s", x) for x in b] + [(i, x) for x in d]))
            for i, (a, b) in enumerate(S) for c, d in T]


def rank(M):
    M = [[Fraction(x) for x in row] for row in M]
    r = 0
    for c in range(len(M[0])):
        p = next((i for i in range(r, len(M)) if M[i][c]), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        for i in range(r + 1, len(M)):
            if M[i][c]:
                f = M[i][c] / M[r][c]
                M[i] = [x - f * y for x, y in zip(M[i], M[r])]
        r += 1
    return r


def check(S, name):
    m = len(S)
    a, b = max(len(x) for x, _ in S), max(len(y) for _, y in S)
    in_a, in_b = {}, {}                         # point -> rows i with point in A_i, columns j as a bit mask
    for i, (x, y) in enumerate(S):
        for p in x: in_a.setdefault(p, []).append(i)
        for p in y: in_b[p] = in_b.get(p, 0) | 1 << i
    points = sorted(set(in_a) & set(in_b), key=lambda p: (-len(in_a[p]) * in_b[p].bit_count(), repr(p)))
    w = [len(in_a[p]) * in_b[p].bit_count() for p in points]
    N = len(points)
    C = [(1 << m) - 1] * m                      # rows of C_1 as bit masks
    W = [m * m]
    ranks = []
    for l in range(N + 1):                      # here C is C_{l+1}
        if m <= 25:
            ranks.append(rank([[row >> j & 1 for j in range(m)] for row in C]))
            require(ranks[-1] <= l + 1, name, "rank", l + 1, ranks[-1])
        if l == N: break
        for i in in_a[points[l]]:
            require(C[i] & in_b[points[l]] == in_b[points[l]], name, "an entry is covered twice")
            C[i] ^= in_b[points[l]]
            require(C[i] >> i & 1, name, "a diagonal entry is covered")
        W.append(sum(row.bit_count() for row in C))
        require(W[-1] == W[-2] - w[l], name, "W", l)
    require(C == [1 << i for i in range(m)] and N + 1 >= m, name, "C_{N+1} is not the identity")
    require(all(W[r - 1] * r >= m * m for r in range(1, m + 1)), name, "W(r) < m^2/r")
    delta = [Fraction(W[r - 1] * r, m * m) - 1 for r in range(1, m + 1)]
    gain = min(max(delta[3 * q - 1], delta[4 * q - 1]) for q in range(1, m // 4 + 1))
    require(gain > 0, name, "no gain on some pair of scales")
    total = sum(sqrt(x) for x in w) / m
    star = sum(1 / sqrt(l * (l + 1)) for l in range(1, m))
    tol = 1e-9
    require(log(m) <= star + tol and star <= total + tol and total <= sqrt(a * b) + tol, name, "chain", star, total)
    print(f"{name}: m={m} a={a} b={b}  log m={log(m):.3f} <= {star:.3f} <= {total:.3f} <= sqrt(ab)={sqrt(a * b):.3f}"
          f"  least gain {float(gain):.3f}", flush=True)


FIVE = five_pairs()
TWO = [(frozenset([0]), frozenset([1])), (frozenset([1]), frozenset([0]))]
S = FIVE
for k in range(1, 5):
    check(S, f"5^{k}")
    if k < 4:
        check(times(S, TWO), f"5^{k} * 2")
        S = times(S, FIVE)
print("all finite checks passed")
