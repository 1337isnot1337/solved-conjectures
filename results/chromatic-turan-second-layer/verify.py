"""Reproduce the polynomial tie comparisons and check the constructions.

Run with Python 3.12+ and no extra packages. The tie comparisons are exact.
Sample graph checks exercise the formulas but do not replace the proof.
"""

from itertools import combinations, product
from math import comb


def require(test, detail):
    if not test:
        raise AssertionError(detail)


def four_parts():
    """Build Q directly from the rooted path and missed sets in PATHS.md."""
    # Edge labels a, b, c are the bits 1, 2, 4 respectively.
    types = [(0, 1), (1, 3), (2, 6), (3, 4),
             (0, 0), (0, 2), (1, 0), (1, 1), (1, 2),
             (2, 0), (2, 2), (2, 4), (3, 0), (3, 2)]
    size = len(types)

    def missing(x, y):
        if x > y:
            return missing(y, x)
        if x >= size:
            return x == y
        i, a = types[x]
        if y >= size:
            return a & (1 << (y - size))
        j, b = types[y]
        path = abs((1 << j) - (1 << i))
        return not (path & (a | b))

    keys = range(size + 3)
    return 4, [2, 3, 3, 2], [[int(bool(missing(i, j))) for j in keys] for i in keys]


def cells(block):
    """Return the number of parts, mark counts, and nonadjacency matrix."""
    if block == "Q":
        return four_parts()
    if block == "P":
        names = ["o1", "o2", "b1", "b2", "x"]
        removed = [("b1", "b2")]
        special = {"x": {"b1", "b2"}}
        marks = [1, 1]
    else:
        names = ["o1", "o2", "o3", "b1", "a2", "b2", "c2", "a3", "b3", "x", "y"]
        removed = list(product(["a2", "b2"], ["a3", "b3"]))
        removed += [("b1", "b2"), ("b1", "c2"), ("b1", "b3")]
        special = {
            "x": {"o1", "b1", "a2", "b2", "a3", "b3", "y"},
            "y": {"o3", "b3", "b1", "b2", "c2", "x"},
        }
        marks = [1, 3, 2]

    def missing(u, v):
        if u in special:
            return v not in special[u]
        if v in special:
            return u not in special[v]
        return u[1] == v[1] or (u, v) in removed or (v, u) in removed

    matrix = [[int(missing(u, v)) for v in names] for u in names]
    return len(marks), marks, matrix


def coefficients(block, enlarged, g):
    """Return coefficients 1 through 4 of the block resolvent at fixed g."""
    parts, marks, matrix = cells(block)
    n = len(matrix)
    offsets = [int(i + 1 in enlarged) - m for i, m in enumerate(marks)]
    offsets.extend([1] * (n - parts))
    v = [1 - g * sum(row[:parts]) for row in matrix]
    w = [
        [matrix[i][j] - g * sum(matrix[i][l] * matrix[l][j] for l in range(parts))
         for j in range(n)]
        for i in range(n)
    ]
    values = []
    y = v
    for _ in range(4):
        ly = [a * b for a, b in zip(offsets, y)]
        values.append(sum(a * b for a, b in zip(v, ly)))
        y = [-sum(a * b for a, b in zip(row, ly)) for row in w]
    return values


def ties():
    # Each coefficient through order four has degree at most five in g.
    for g in range(-2, 4):
        b = 1 - g
        p0, p1, p2, p12 = [coefficients("P", s, g) for s in ((), (1,), (2,), (1, 2))]
        d0, d1, d3, d13 = [coefficients("D", s, g) for s in ((), (1,), (3,), (1, 3))]

        def check(positive, negative, expected):
            for i, value in enumerate(expected):
                got = sum(v[i] for v in positive) - sum(v[i] for v in negative)
                require(got == value, (g, i + 1, got, value))

        check([p12, p0], [p1, p2], [0, 0, 2 * b**4])
        check([d1, p0], [d0, p1], [0, 0, b**2 * (4*b - 2*g*(1 - 2*g))])
        check([d1], [d3], [0, 0, 0, 6 * b**2 * (1 - g + g*g)])
        check([d13, d0], [d1, d3], [0, 0, 0, (2*g - 4) * b**4])
        q0, q1, q14, q124, q1234 = [
            coefficients("Q", s, g)
            for s in ((), (1,), (1, 4), (1, 2, 4), (1, 2, 3, 4))
        ]
        d123 = coefficients("D", (1, 2, 3), g)
        check([q1, d0], [q0, d1], [0, 0, 4*b**3])
        check([q1, q1], [q14, q0], [0, 0, 0, 2*b**4])
        check([q124, d13], [q14, d123], [0, 0, 2*b**2*(g*g - 3*g + 3)])
        check([q1234, q14], [q124, q124], [0, 0, 2*b**4])
    print("All eight polynomial comparisons passed at six distinct integer points.")


def colorable(adjacency, q):
    order = sorted(range(len(adjacency)), key=lambda i: -sum(adjacency[i]))
    colors = {}

    def visit(pos, used):
        if pos == len(order):
            return True
        i = order[pos]
        for t in range(min(used + 1, q)):
            if any(adjacency[i][j] and c == t for j, c in colors.items()):
                continue
            colors[i] = t
            if visit(pos + 1, max(used, t + 1)):
                return True
            del colors[i]
        return False

    return visit(0, 0)


def blocks():
    for name, chromatic in [("P", 3), ("D", 5), ("Q", 7)]:
        parts, _, nonedges = cells(name)
        n = len(nonedges)
        adjacency = [[1 - x for x in row] for row in nonedges]
        for i, row in enumerate(adjacency):
            require(not row[i] and row == [r[i] for r in adjacency], name)
        clique = max(len(s) for k in range(n + 1) for s in combinations(range(n), k)
                     if all(adjacency[i][j] for i, j in combinations(s, 2)))
        require(clique == parts, (name, clique))
        require(not colorable(adjacency, chromatic - 1), name)
        require(colorable(adjacency, chromatic), name)
        print(f"{name} has clique number {clique} and chromatic number {chromatic}.")


def edge_count(name, sizes):
    if name == "I":
        return sizes[0], 0
    parts, marks, matrix = cells(name)
    weights = [a - b for a, b in zip(sizes, marks)] + [1] * (len(matrix) - parts)
    require(min(weights) > 0, (name, weights))
    e = sum(weights[i] * weights[j] for i, j in combinations(range(len(matrix)), 2)
            if not matrix[i][j])
    return sum(weights), e


def joins():
    count = 0
    for k in range(2, 11):
        for r in range((4*k + 2)//3, 3*k + 1):
            if 2*r < 3*k:
                names = ["D"] * (3*r - 4*k) + ["Q"] * (3*k - 2*r)
            else:
                a = max(0, 2*k - r)
                names = ["I"] * (r - 2*k + a) + ["D"] * a + ["P"] * (k - 2*a)
            sizes = [[6] * {"I": 1, "D": 3, "P": 2, "Q": 4}[name] for name in names]
            order = [(j, 0) for j, name in enumerate(names) if name == "I"]
            order += [(j, h) for h in (0, 3) for j, name in enumerate(names) if name == "Q"]
            order += [(j, h) for h in (0, 2) for j, name in enumerate(names) if name == "D"]
            order += [(j, h) for j, name in enumerate(names) if name == "P" for h in (0, 1)]
            order += [(j, h) for j, name in enumerate(names) if name == "Q" for h in (1, 2)]
            order += [(j, 1) for j, name in enumerate(names) if name == "D"]
            require(len(order) == len(set(order)) == r, (k, r))
            for residue, (j, h) in enumerate(order):
                n = e = 0
                for name, part in zip(names, sizes):
                    m, inner = edge_count(name, part)
                    e += inner + n * m
                    n += m
                require(n == 6*r + residue + k, n)
                p, b = divmod(n+k, r)
                turan = comb(n+k, 2) - (r-b)*comb(p, 2) - b*comb(p+1, 2)
                require(e == turan - k*n + k - comb(k, 2) - max(0, 4*k-2*r, 16*k-10*r), (k, r, n))
                sizes[j][h] += 1
                count += 1
    print(f"Edge count passed for {count} joins covering all tested residues.")


if __name__ == "__main__":
    ties()
    blocks()
    joins()
