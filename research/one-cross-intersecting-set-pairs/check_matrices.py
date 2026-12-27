"""Finite checks for the proof on 1-cross intersecting set pair systems.

Builds the examples of Furedi, Gyarfas and Kiraly from a five-point system and
products, up to 625 pairs. Tests the 1-cross condition, the matrices C_r, the
formula of Lemma 2, the two scales of Proposition 3 and the bound (2.2)
on them. The proof does not use this script. It needs numpy. A failed check
raises CheckFailed, also under python3 -O.
"""
from math import log, sqrt
import numpy as np


class CheckFailed(Exception):
    pass


def require(condition, *details):
    if not condition:
        raise CheckFailed(*details)


def pentagon():
    """Five pairs of 2-sets on five points: consecutive points and the rest of a 5-cycle."""
    from itertools import combinations, product
    two = [frozenset(c) for c in combinations(range(5), 2)]
    A = [frozenset((i, (i + 1) % 5)) for i in range(5)]
    for B in product(two, repeat=5):
        if all(len(A[i] & B[j]) == (i != j) for i in range(5) for j in range(5)):
            return [(set(a), set(b)) for a, b in zip(A, B)]
    raise CheckFailed("no system of five pairs")


def times(S, T):
    """Product system: one copy of the points of T for each pair of S."""
    out = []
    for i, (a, b) in enumerate(S):
        for c, d in T:
            out.append(({("s", x) for x in a} | {(i, x) for x in c},
                        {("s", x) for x in b} | {(i, x) for x in d}))
    return out


def check(S, name):
    m = len(S)
    pts = sorted(set().union(*(a | b for a, b in S)), key=repr)
    pos = {x: i for i, x in enumerate(pts)}
    A = np.zeros((m, len(pts)), dtype=np.int64); B = A.copy()
    for i, (a, b) in enumerate(S):
        A[i, [pos[x] for x in a]] = 1; B[i, [pos[x] for x in b]] = 1
    require((A @ B.T == 1 - np.eye(m, dtype=np.int64)).all(), name, "not 1-cross intersecting")
    w = A.sum(0) * B.sum(0)
    order = np.argsort(-w, kind="stable"); order = order[w[order] > 0]
    w, A, B = w[order], A[:, order], B[:, order]
    N = len(w); a, b = max(len(x) for x, _ in S), max(len(y) for _, y in S)
    W = m + np.append(np.cumsum(w[::-1])[::-1], 0)          # W[r-1] is W(r)
    require(W[0] == m * m and W[N] == m and N + 1 >= m, name, "ends of W")
    require(all(W[r - 1] * r >= m * m for r in range(1, m + 1)), name, "W(r) >= m^2/r")
    # Lemma 2 at a few ranks
    for r in sorted({1, 2, 3, 4, m // 3, m // 2, m - 1} - {0}):
        C = np.ones((m, m)) - A[:, :r - 1] @ B[:, :r - 1].T
        require(set(np.unique(C)) <= {0, 1} and (np.diag(C) == 1).all() and C.sum() == W[r - 1], name, r, "C_r")
        U, s, _ = np.linalg.svd(C); rank = int((s > 1e-9).sum())
        require(rank <= r, name, r, "rank", rank)
        P = U[:, :r] @ U[:, :r].T
        require(abs(((C - m / r * P) ** 2).sum() - (W[r - 1] - m * m / r)) < 1e-6 * m * m, name, r, "Lemma 2")
    delta = [W[r - 1] * r / m ** 2 - 1 for r in range(1, m + 1)]
    worst = min(max(delta[3 * q - 1], delta[4 * q - 1]) for q in range(1, m // 4 + 1))
    total = np.sqrt(w).sum() / m
    star = sum(1 / sqrt(l * (l + 1)) for l in range(1, m))
    require(worst > 0, name, "Proposition 3")
    require(log(m) <= star <= total + 1e-9 <= sqrt(a * b) + 2e-9, name, "bounds", star, total)
    print(f"{name}: m={m} a={a} b={b} N={N}  log m={log(m):.3f} <= sum sqrt(w)/m={total:.3f} <= sqrt(ab)={sqrt(a*b):.3f}"
          f"  smallest max(delta_3q, delta_4q)={worst:.3f}", flush=True)
    return worst


P5 = pentagon()
one = [({0}, {1}), ({1}, {0})]
S, k = P5, 1
while len(S) <= 625:
    check(S, f"pentagon^{k}")
    if 2 * len(S) <= 625: check(times(S, one), f"pentagon^{k} x two pairs")
    S, k = times(S, P5), k + 1
print("all finite checks passed")
