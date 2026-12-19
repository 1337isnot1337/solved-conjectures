"""Finite checks for the binary reversal argument. Run with assertions enabled."""

from itertools import combinations
from math import log2
from random import Random


def basis(vectors):
    """Reduced only at the leading one. Zero is not a basis vector."""
    result = {}
    for vector in vectors:
        while vector and vector.bit_length() in result:
            vector ^= result[vector.bit_length()]
        if vector:
            result[vector.bit_length()] = vector
    return result


def span(vectors):
    values = {0}
    for x in vectors:
        values |= {x ^ y for y in values}
    return values


def spanning_check(X):
    """Check all of W can use the same retained set and two extra labels."""
    W = span(X)
    A = set(X)
    pivots = []
    while True:
        for x in sorted(X):
            union = A | {a ^ x for a in A}
            if 4 * len(union) >= 5 * len(A):
                pivots.append(x)
                A = union
                break
        else:
            break
    assert len(pivots) <= 4 * log2(len(W) / len(X)) + 1e-9
    assert {x ^ y ^ h for x in X for y in X for h in span(pivots)} == W


def scan(labels, order, opposite):
    W = span(basis(labels[y] for y in opposite).values())
    P = set()
    for forward in (True, False):
        columns = []
        for i in (order if forward else reversed(order)):
            q = min(labels[i] ^ w for w in W)
            v = 2 * q + 1 if forward else q
            if v not in span(columns):
                P.add(i)
                columns.append(v)
    # Check inconsistency for every skipped position, with no tournament
    # assumption on the ordered labels. A duplicate label may straddle it.
    Z = W & span(labels[i] for i in P)
    r = len(basis(labels)) - len(basis(W))
    assert len(P) <= 2 * r + 1 and len(basis(Z)) <= r + 1
    for j, x in enumerate(order):
        if x in P:
            continue
        before = set(order[:j])
        equations = [2 * labels[i] + int(i in before) for i in P]
        equations.extend(2 * z for z in basis(Z).values())
        assert 1 in span(equations)


def check_witnesses(labels):
    reps = list(dict((x, i) for i, x in enumerate(labels)).values())
    mid = sorted(reps)[len(reps) // 2]
    n = len(labels)
    scan(labels, list(range(mid)), range(mid, n))
    scan(labels, list(range(n - 1, mid, -1)), range(mid + 1))


def main():
    assert __debug__
    count = 0
    for k in range(1, 17):
        for X in combinations(range(16), k):
            spanning_check(X)
            count += 1
    print(count, "nonempty binary label sets in dimension four")
    rng = Random(902)
    count = 0
    for d in range(7):
        for _ in range(120):
            labels = [2 * rng.randrange(1 << d) + 1 for _ in range(rng.randrange(1, 24))]
            check_witnesses(labels)
            count += 1
    print(count, "ordered label lists checked in both directions")


if __name__ == "__main__":
    main()
