"""Direct finite checks of the matching displacements and four-socket repair."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import prod

from verify_private_bisection_entropy import flows


def rank5(rows):
    basis = {}
    for row in rows:
        row = [v % 5 for v in row]
        for j in sorted(basis):
            value = row[j]
            row = [(a - value * b) % 5 for a, b in zip(row, basis[j])]
        if any(row):
            j = next(j for j, value in enumerate(row) if value)
            inv = pow(row[j], -1, 5)
            basis[j] = [a * inv % 5 for a in row]
    return len(basis)


def vertices_reached(graph, start):
    reached = {start}
    stack = [start]
    while stack:
        for w in graph[stack.pop()]:
            if w not in reached:
                reached.add(w)
                stack.append(w)
    return reached


def cycle_rank(n, edges):
    graph = [[] for _ in range(n)]
    for u, v in edges:
        graph[u].append(v)
        graph[v].append(u)
    remaining = set(range(n))
    components = 0
    while remaining:
        remaining -= vertices_reached(graph, next(iter(remaining)))
        components += 1
    return len(edges) - n + components


def stars(n, edges, values):
    out = [[] for _ in range(n)]
    for (u, v), val in zip(edges, values):
        out[u].append(val)
        out[v].append(-val % 5)
    return out


def repeated(row):
    return next(value for value in row if row.count(value) == 2)


def check_closed(n, edges):
    groups = defaultdict(list)
    for f in flows(n, edges):
        groups[tuple(map(repeated, stars(n, edges, f)))].append(f)
    locked = 0
    for population in groups.values():
        f = population[0]
        diffs = [[(a-b) % 5 for a, b in zip(g, f)] for g in population]
        flexible = [i for i in range(len(edges)) if any(row[i] for row in diffs)]
        rank = cycle_rank(n, [edges[i] for i in flexible])
        assert rank == rank5(diffs)
        for p, q in combinations(flexible, 2):
            if any(all((row[p] - sign * row[q]) % 5 == 0 for row in diffs)
                   for sign in (1, -1)):
                assert cycle_rank(n, [edges[i] for i in flexible if i not in (p, q)]) == rank-1
                locked += 1
    return len(groups), locked


def can_switch(n, edges, f, uv, sockets, word):
    u, v = uv
    a = dict(zip((x for x in range(n) if x not in uv), word))
    active = set(a)
    for i, (x, y) in enumerate(edges):
        if x not in a or y not in a or (a[x] + a[y]) % 5 == 0:
            continue
        if f[i] != a[x]:
            active.discard(x)
        if -f[i] % 5 != a[y]:
            active.discard(y)
    graph = [[] for _ in range(n + len(sockets))]
    leaf = {edge: n + j for j, edge in enumerate(sockets)}
    for i, (x, y) in enumerate(edges):
        if x in uv or y in uv:
            if i not in leaf:
                continue
            if x in uv:
                x, y, value = y, leaf[i], -f[i] % 5
            else:
                y, value = leaf[i], f[i]
            if x not in active:
                continue
        else:
            value = f[i]
            if x not in active or y not in active or (a[x] + a[y]) % 5:
                continue
        if (a[x] in (1, 2)) == (value == a[x]):
            graph[x].append(y)
        else:
            graph[y].append(x)
    left = {leaf[i] for i in sockets if u in edges[i]}
    right = {leaf[i] for i in sockets if v in edges[i]}
    return any(vertices_reached(graph, s) & targets
               for sources, targets in ((left, right), (right, left)) for s in sources)


def check_open(n, original):
    uv = original[0]
    u, v = uv
    edges = original[1:]
    remap = {x: i for i, x in enumerate(x for x in range(n) if x != v)}
    remap[v] = remap[u]
    quotient = [(remap[x], remap[y]) for x, y in edges]
    sockets = [i for i, ends in enumerate(edges) if u in ends or v in ends]
    groups = defaultdict(list)
    for f in flows(n-1, quotient):
        rows = stars(n, edges, f)
        word = tuple(repeated(rows[x]) for x in range(n) if x not in uv)
        boundary = tuple(tuple(rows[x]) for x in uv)
        # Independent incidence weights, including ports.
        weight = prod((3*x+j+2) for x in range(n) if x not in uv
                      for j, val in enumerate(rows[x]) if val != repeated(rows[x]))
        groups[word].append((f, boundary, weight))
    fails = passes = 0
    for word, population in groups.items():
        private = [f for f, (i, _), _weight in population if sum(i) % 5 == 0]
        if not private:
            continue
        repair = any(sum(i) % 5 for _, (i, _), _ in population)
        assert can_switch(n, edges, private[0], uv, sockets, word) == repair
        if repair:
            passes += 1
            continue
        fails += 1
        counts = defaultdict(int)
        for _, ij, weight in population:
            counts[ij] += weight
        for (i, j), (k, l) in product(list(counts), repeat=2):
            assert counts[i,j] * counts[k,l] == counts[i,l] * counts[k,j]
    # Shortest exterior path. Its incident residues synchronize the two
    # through-currents even when all exterior repeated-value sectors are used.
    previous = {u: None}
    queue = [u]
    for x in queue:
        for a, b in edges:
            if x not in (a, b):
                continue
            y = b if x == a else a
            if y not in previous:
                previous[y] = x
                queue.append(y)
    path = [v]
    while path[-1] != u:
        path.append(previous[path[-1]])
    interior = set(path[1:-1])
    tests = [i for i, (a, b) in enumerate(edges) if a in interior or b in interior]
    assert len(tests) <= 2 * len(path) - 3
    private_rows = [(f, (i[0], j[0])) for population in groups.values()
                    for f, (i, j), _ in population if sum(i) % 5 == 0]
    for reference, observed in private_rows:
        for scalar in (2, 3, 4):
            retained = {pair for f, pair in private_rows
                        if all(f[i] in (reference[i], scalar * reference[i] % 5) for i in tests)}
            assert retained == {observed, tuple(scalar * a % 5 for a in observed)}
    return passes, fails, 3 * len(private_rows)


def determinant(matrix):
    matrix = [list(map(Fraction, row)) for row in matrix]
    value = 1
    for i in range(len(matrix)):
        pivot = next((j for j in range(i, len(matrix)) if matrix[j][i]), None)
        if pivot is None:
            return 0
        if pivot != i:
            matrix[i], matrix[pivot] = matrix[pivot], matrix[i]
            value = -value
        value *= matrix[i][i]
        for j in range(i+1, len(matrix)):
            ratio = matrix[j][i] / matrix[i][i]
            for k in range(i+1, len(matrix)):
                matrix[j][k] -= ratio * matrix[i][k]
    return value


def check_determinant():
    # A tagged K3,3. Using powers 2^(2^i) gives distinct matching monomials
    # whose largest cannot cancel even after specializing.
    es = list(product(range(3), repeat=2))
    A = [[2 ** (2 ** i) for i in range(3*j, 3*j + 3)] for j in range(3)]
    det = determinant(A)
    marked = [0, 1, 4, 8]
    t = len(marked)
    B = [[0]*t for _ in marked]
    for i, k in enumerate(marked):
        _, right = es[k]
        for j, l in enumerate(marked):
            left, column = es[l]
            minor = [[A[u][v] for v in range(3) if v != right]
                     for u in range(3) if u != left]
            B[i][j] = (-1)**(left+right) * determinant(minor) * A[left][column] / det
    for z in product(range(2), repeat=t):
        direct = [row[:] for row in A]
        for bit, index in zip(z, marked):
            x, y = es[index]
            direct[x][y] *= bit
        kernel = [[int(i == j) + (z[i]-1)*B[i][j] for j in range(t)] for i in range(t)]
        assert determinant(direct) == det * determinant(kernel)


def main():
    cube = [(v, v ^ bit) for v in range(8) for bit in (1, 2, 4) if v < (v ^ bit)]
    petersen = ([(i, (i+1) % 5) for i in range(5)] +
                [(i+5, (i+2) % 5 + 5) for i in range(5)] +
                [(i, i+5) for i in range(5)])
    for name, n, es in (("cube", 8, cube), ("Petersen", 10, petersen)):
        sectors, locks = check_closed(n, es)
        positive, negative, filters = check_open(n, es)
        print(f"{name}: {sectors} sector spans, {locks} variable wire-pair bonds, "
              f"{positive} restorable and {negative} failed exterior sectors, "
              f"{filters} localized correlation tests.")
    check_determinant()
    print("All 16 exact marked determinant evaluations passed.")


if __name__ == "__main__":
    main()
