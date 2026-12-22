"""Emit necessary conditions for three weight-two hull vertices, in DIMACS CNF.

Run with Python 3 and redirect stdout to a file. The default is 15 ordinary
points, with reflection symmetry broken. See weighted-hull-triangle.md.
"""

import argparse
from itertools import combinations


def formula(n, symmetry=True):
    variables = {}
    clauses = []

    def bit(kind, *indices):
        key = (kind,) + indices
        return variables.setdefault(key, len(variables) + 1)

    def implies(conclusion, *premises):
        # None in the conclusion means these premises are incompatible.
        clause = [-x for x in premises]
        if conclusion is not None:
            clause.append(conclusion)
        clauses.append(clause)

    def edge(color):
        return {(i, j): bit(color, i, j) for i, j in combinations(range(n), 2)}

    a, b, c = [edge(color) for color in "ABC"]
    for e in a:
        clauses.extend([[a[e], b[e], c[e]], [-a[e], -b[e]],
                        [-a[e], -c[e]], [-b[e], -c[e]]])
    for i, j, k in combinations(range(n), 3):
        for f in (a, b):
            implies(f[i, k], f[i, j], f[j, k])
            implies(-f[i, k], -f[i, j], -f[j, k])

    def path(kind, i, k, d):
        """A path on ordinary points from i to k with d edges."""
        assert 1 <= d <= k - i
        if d == 1:
            # A cup or cap of one edge is automatic. Its premise is omitted.
            assert kind in ("a", "left")
            return a[i, k] if kind == "a" else -a[i, k]
        return bit(kind, i, k, d)

    for i, k in a:
        for j in range(i + 1, k):
            for d in range(1, min(j - i, 4) + 1):
                # Every cup is A* followed by an arbitrary edge and then B*.
                if d <= 2:
                    implies(path("a", i, k, d + 1), path("a", i, j, d), a[j, k])
                if d <= 3:
                    implies(path("cup", i, k, d + 1), path("a", i, j, d))
                previous = [path("cup", i, j, d)] if d > 1 else []
                implies(path("cup", i, k, d + 1), b[j, k], *previous)

                # A cap starts with non-A, continues with C, ends with non-B.
                # "left" denotes the part before that last edge.
                if d <= 2:
                    implies(path("left", i, k, d + 1), path("left", i, j, d), c[j, k])
                if d <= 3:
                    end = path("cap", i, k, d + 1) if d < 3 else None
                    implies(end, path("left", i, j, d), -b[j, k])

        # Shorten a path by deleting an interior vertex.
        for kind, bound in (("a", 3), ("cup", 5), ("left", 3), ("cap", 3)):
            for d in range(3, min(k - i, bound) + 1):
                implies(path(kind, i, k, d - 1), path(kind, i, k, d))

        # Two paths with shared endpoints, a long cup, or a cup extended by r.
        for d in (4, 5):
            if k - i >= d:
                implies(None, path("cup", i, k, d), path("cap", i, k, 7 - d))
        if k - i >= 5:
            for j in range(k + 1, n):
                implies(None, path("cup", i, k, 5), b[k, j])
        if k - i >= 3:
            for j in range(k + 1, n):
                implies(None, path("a", i, k, 3), a[k, j])

    # A cup from q starts with q and two ordinary points with a non-A
    # edge between them. Further edges are B. Reflect for r.
    points = list(range(n))
    for side, f, g, seq in [("q", a, b, points), ("r", b, a, points[::-1])]:
        for ix, i in enumerate(seq):
            for jx in range(ix + 1, n):
                j = seq[jx]
                e = min(i, j), max(i, j)
                implies(bit(side, j, 2), -f[e])
                for d in (2, 3, 4):
                    if ix + 1 >= d:
                        end = bit(side, j, d + 1) if d < 4 else None
                        implies(end, bit(side, i, d), g[e])
                if jx >= 3:
                    # A point above the chord gives an opposing two-edge cap.
                    implies(None, bit(side, j, 4), f[e])

    if symmetry:
        clauses.append([-a[0, n - 1]])
    return variables, clauses


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("-n", type=int, default=15)
    parser.add_argument("--no-symmetry", action="store_true")
    args = parser.parse_args()
    if args.n < 2:
        parser.error("need at least two ordinary points")
    variables, clauses = formula(args.n, not args.no_symmetry)
    print("p cnf", len(variables), len(clauses))
    for clause in clauses:
        print(*clause, 0)
