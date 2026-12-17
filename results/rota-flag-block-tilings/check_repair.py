"""Replay the random cut lemma with exact probabilities, including directed cycles."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations


def check(rows, rank):
    n = len(rows)
    colors = [frozenset(range(i*n, (i+1)*n)) for i in range(n)]
    ground = frozenset().union(*colors)
    labels = sum(rows, ())

    @cache
    def r(A):
        return rank(frozenset(labels[x] for x in A))

    def closure(A):
        return frozenset(e for e in ground if r(A | {e}) == r(A))

    assert all(r(B) == n for B in colors)
    tests = {ground - {e} for e in ground} | {ground}
    for j in range(n):
        tests.update(closure(frozenset(A)) for A in combinations(ground, j))
    assert all(n*r(F) > len(F) for F in tests if 0 < len(F) < n*n)
    counts = Counter()

    def step(S, D, unused, mass):
        assert r(D) == len(D) == n and S <= D and D-S <= B
        surplus = r(S | P) + r(S | Q) - len(S) - n
        assert surplus >= 1
        if not unused:
            side = Q if (D-S) <= P else P
            other = S | {min(u for u in side if r(S | {u}) == n)}
            assert all(len(R & C) == 1 for C in colors for R in (D, other))
            counts["leaves"] += 1
            yield mass, D, other
            return
        H = closure(S | P) & closure(S | Q) if surplus == 1 else closure(S)
        Y = unused[0]
        edges = {}
        for u in D-H:
            # Prefer a non-loop when available.
            edges[u] = min((u == v, v, y) for y in Y-H if r(Y-{y} | {u}) == n
                           for v in D-H if r(D-{v} | {y}) == n)
        path = []
        u = min(edges)
        while u not in path:
            path.append(u)
            u = edges[u][1]
        cycle = path[path.index(u):]
        counts[f"cycle_{len(cycle)}"] += 1
        for u in cycle:
            _, v, y = edges[u]
            yield from step(S | {y}, D-{v} | {y}, unused[1:], mass / len(cycle))

    for B in colors:
        for size in range(1, n):
            for part in combinations(B, size):
                if min(B) not in part:
                    continue
                P = frozenset(part)
                Q = B-P
                x = min(ground - closure(P) - closure(Q))
                unused = [Y for Y in colors if Y != B and x not in Y]
                b = min(u for u in B if r(B-{u} | {x}) == n)
                pairs = list(step(frozenset({x}), B-{b} | {x}, unused, Fraction(1)))
                assert sum(t for t, _, _ in pairs) == 1
                for F in tests:
                    cost = sum(t*(2*r(F) - len(D & F) - len(E & F)) for t, D, E in pairs)
                    assert cost <= 5*(n*r(F)-len(F))
                    counts["budget_checks"] += 1
                counts["cuts"] += 1
    return counts


def binary(A):
    span = {0}
    for v in A:
        span |= {x ^ v for x in span}
    return len(span).bit_length() - 1


def vamos(A):
    forbidden = any(A == {2*i, 2*i+1, 2*j, 2*j+1}
                    for i, j in combinations(range(4), 2) if (i, j) != (2, 3))
    return min(4, len(A)) - int(forbidden)


if __name__ == "__main__":
    first = check([(1, 2, 4), (3, 5, 7), (6, 1, 2)], binary)
    second = check([(0, 2, 4, 6), (1, 3, 5, 7), (0, 1, 4, 7), (2, 3, 5, 6)], vamos)
    totals = first + second
    assert (totals["cuts"], totals["budget_checks"], totals["cycle_2"]) == (37, 2885, 10)
    print(first)
    print(second)
