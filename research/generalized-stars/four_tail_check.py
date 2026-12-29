"""Regression tests for four-tail.md. Only the optional SAT replay uses PySAT."""

from itertools import combinations, permutations, product
import sys


def words(sizes):
    if not any(sizes):
        yield ()
    for i, count in enumerate(sizes):
        if count:
            for tail in words(sizes[:i]+(count-1,)+sizes[i+1:]):
                yield (i,) + tail


def groups():
    """Compute supports of the three sums, then check all group orders."""
    count = 0
    for r in (8, 9):
        sizes = (3, 3, r-6)
        for A, B in ((2, 2), (2, 3), (3, 2), (3, 5), (5, 3)):
            D, J = A*B, min(A, B)
            tuples = [row for start in range(0, D, J)
                      for row in product(range(start, start+J), repeat=3)]
            assert len(tuples) == D*J*J
            support = {}
            for x in range(3):
                for mask in range(8):
                    seen = {}
                    for row in tuples:
                        key = tuple(y for i, y in enumerate(row) if mask >> i & 1)
                        seen.setdefault(key, set()).add(row[x])
                    support[x, mask] = max(map(len, seen.values()))
            for order in words(sizes):
                tests = []
                for length in (4, 3):
                    suffix = order[-length:]
                    known = sum(1 << i for i in range(3) if i not in suffix)
                    for j, x in enumerate(suffix):
                        threshold = (A if j == 0 else D) if length == 4 else B
                        tests.append(suffix.count(x) == 1 and support[x, known] <= threshold)
                assert any(tests)
                count += 1
    return count


def sat(r, first, solver):
    """Independently forbid all charging orders on tails of size at most four."""
    from pysat.solvers import Solver

    second = 'B' if first == 'A' else 'A'
    levels = (first, second, 'D')
    V = range(r)
    tails = [frozenset(S) for k in range(1, 5) for S in combinations(V, k)]
    # True means at most q choices given every coordinate outside S.
    ids = {(S, x, q): i+1 for i, (S, x, q) in enumerate(
        (S, x, q) for S in tails for x in S for q in levels)}
    clauses = []
    for S in tails:
        for x in S:
            for q, p in zip(levels, levels[1:]):
                clauses.append([-ids[S, x, q], ids[S, x, p]])
            for y in S-{x}:
                for q in levels:
                    clauses.append([-ids[S, x, q], ids[S-{y}, x, q]])
            if len(S) == 4:
                clauses.append([ids[S, x, 'A']] + [ids[S, y, 'D'] for y in S-{x}]
                               + [ids[S-{x}, y, 'B'] for y in S-{x}])
    charges = {'DDDD', 'BBB'}
    if r == 8:
        charges.update(''.join(q) for q in permutations('D'+first*2))
    for word in sorted(charges):
        for order in permutations(V, len(word)):
            clauses.append([-ids[frozenset(order[j:]), x, word[j]]
                            for j, x in enumerate(order)])
    # Name safe sets for propagation of union closure.
    for q, cap in (('D', 4), ('B', 3)):
        for S in tails:
            if len(S) > cap:
                continue
            safe = ids[S, None, q] = len(ids) + 1
            clauses.append([safe] + [ids[S, x, q] for x in S])
            clauses.extend([-safe, -ids[S, x, q]] for x in S)
            smaller = [frozenset(X) for j in range(1, len(S)) for X in combinations(S, j)]
            for X, Y in combinations(smaller, 2):
                if X | Y == S:
                    clauses.append([-ids[X, None, q], -ids[Y, None, q], safe])
            if len(S) == cap:
                clauses.append([safe] + [ids[T, None, q] for T in smaller])
    # By exact-size selection there is an F-four-set and, on ten points,
    # a disjoint G-triple. Relabel these sets to reduce symmetry.
    U = frozenset(range(4))
    clauses.extend([-ids[U, x, 'D']] for x in U)
    if r == 10:
        T = frozenset(range(4, 7))
        clauses.extend([-ids[T, x, 'B']] for x in T)
    with Solver(name=solver, bootstrap_with=clauses) as instance:
        assert instance.solve() is False
    return len(ids), len(clauses)


if __name__ == '__main__':
    print('Group orders', groups())
    if len(sys.argv) == 3 and sys.argv[1] == '--sat':
        for r in (8, 10):
            for first in ('A', 'B'):
                print('Rank, smaller degree, variables and clauses',
                      r, first, sat(r, first, sys.argv[2]), flush=True)
