"""Physical unit-cycle switches, minimum virtual currents, and the path count."""

from itertools import combinations, product

from verify_deficient_cycle_erasure import bisection_data, components, edge_union
from verify_magnitude_cut_matchings import graph_data


ODD = (0, 1, -3, 3, -1)


def divergences(edges, currents, n):
    total = [0] * n
    for (u, v), value in zip(edges, currents):
        total[u] += value
        total[v] -= value
    return total


def check_switch(half_lengths):
    # Build saturated tracks with one extra heavy edge beyond each end of
    # the tested segment. Oppositely signed copies cap all open light sockets.
    edges = []
    values = []
    traversal = []
    offsets = []
    n = 0
    for j in half_lengths:
        offsets.append(n)
        n += 2 * j + 4
    for copy in range(2):
        sign = 1 - 2 * copy
        for i, (start, j) in enumerate(zip(offsets, half_lengths)):
            first = copy * n + start
            last = first + 2 * j + 3
            for v in range(first, last):
                if not copy and first < v < last - 1:
                    traversal.append(len(edges))
                edges.append((v, v + 1))
                values.append(3 * sign if (v - first) % 2 else -3 * sign)
            if not copy:
                traversal.append(len(edges))
            edges.append((last - 1, copy * n + offsets[(i + 1) % len(offsets)] + 1))
            values.append(sign)
    for start, j in zip(offsets, half_lengths):
        last = start + 2 * j + 3
        for v in range(start, last + 1):
            site_sign = 1 if (v - start) % 2 else -1
            if v in (start, last):
                sockets = [site_sign] * 2
            elif v in (start + 1, last - 1):
                sockets = []
            else:
                sockets = [-site_sign]
            for value in sockets:
                edges.append((v, v + n))
                values.append(value)

    degree = [0] * (2 * n)
    for u, v in edges:
        degree[u] += 1
        degree[v] += 1
    assert set(degree) == {3}
    before = divergences(edges, values, 2 * n)
    assert set(before) == {-5, 5}
    old_heavy = sum(abs(value) == 3 for value in values)
    for edge in traversal:
        values[edge] = ODD[(values[edge] + 1) % 5]
    after = divergences(edges, values, 2 * n)
    assert set(after) == {-5, 5}
    assert old_heavy - sum(abs(value) == 3 for value in values) == sum(half_lengths)
    assert sum(x != y for x, y in zip(before, after)) == 2 * sum(half_lengths)


def check_virtual(edges, p, q):
    adjacency, parent, order, chords, _ = graph_data(edges)
    n = len(adjacency)
    cuts = [sum(1 << i for i, (u, v) in enumerate(edges) if (s >> u ^ s >> v) & 1)
            for s in range(1 << n)]
    best = len(edges) + 1
    minima = []
    for chord_values in product(range(1, 5), repeat=len(chords)):
        balance = [0] * n
        balance[p], balance[q] = 2, -2
        values = [0] * len(edges)
        for i, value in zip(chords, chord_values):
            u, v = edges[i]
            balance[u] += value
            balance[v] -= value
            values[i] = value
        for v in reversed(order[1:]):
            u, i = parent[v]
            values[i] = (balance[v] if edges[i][1] == v else -balance[v]) % 5
            balance[u] += balance[v]
        if not all(values):
            continue
        currents = tuple(ODD[x] for x in values)
        heavy = sum(abs(value) == 3 for value in currents)
        if heavy < best:
            best, minima = heavy, []
        if heavy == best:
            minima.append(currents)
    assert minima
    deficient = 0
    for currents in minima:
        heavy = sum(1 << i for i, x in enumerate(currents) if abs(x) == 3)
        parts, _ = components(edges, heavy, n)
        assert heavy.bit_count() == n - len(parts)
        div = divergences(edges, currents, n)
        div[p] += 2
        div[q] -= 2
        assert set(div) == {-5, 5}
        positive = sum(1 << v for v in range(n) if div[v] > 0)
        maximum, shores = bisection_data(edges, n, positive, cuts)
        assert maximum in (0, 2)
        if maximum == 0:
            continue
        deficient += 1
        union = edge_union(shores, cuts)
        assert not union & ~heavy
        clean = sum(1 << i for i, (u, v) in enumerate(edges)
                    if union & (1 << i) and p not in (u, v) and q not in (u, v))
        parts, neighbors = components(edges, clean, n)
        paths = [part for part in parts if len(part) >= 2]
        index = {v: i for i, path in enumerate(paths) for v in path if len(neighbors[v]) == 2}
        k = len(paths)
        next_paths = [[] for _ in paths]
        indeg = [0] * k
        exterior = 0
        for (u, v), val in zip(edges, currents):
            if abs(val) != 1:
                continue
            if val < 0:
                u, v = v, u
            if u in index and v in index:
                next_paths[index[u]].append(index[v])
                indeg[index[v]] += 1
            elif u in index or v in index:
                exterior += 1
        order = [i for i in range(k) if not indeg[i]]
        for i in order:
            for j in next_paths[i]:
                indeg[j] -= 1
                if not indeg[j]:
                    order.append(j)
        assert len(order) == k
        assert union.bit_count() <= 4 + k + k * exterior + 2 * (k * k // 4)
    return len(minima), deficient


def check_count():
    # Test DAGs with parallel links. Add the smallest number of exterior
    # sockets that gives each path an admissible alternating incidence list.
    count = 0
    for k in range(1, 6):
        pairs = list(combinations(range(k), 2))
        multiplicities = range(3 if k < 5 else 2)
        for counts in product(multiplicities, repeat=len(pairs)):
            balance = [0] * k
            for (u, v), m in zip(pairs, counts):
                balance[u] -= m
                balance[v] += m
            exterior = sum(max(0, abs(d) - 1) for d in balance)
            assert 2 * sum(counts) <= (k - 1) * exterior + 2 * (k * k // 4)
            count += 1
    return count


def main():
    cycles = [js for m in range(1, 5) for js in product(range(4), repeat=m)]
    for js in cycles:
        check_switch(js)
    print(f"{len(cycles)} physical switches, including neutral loops and digons")
    cube = [(u, u ^ bit) for u in range(8) for bit in (1, 2, 4) if u < (u ^ bit)]
    split = [e for e in combinations(range(4), 2) if e != (0, 1)] + [(0, 4), (1, 4)]
    bridge = split + [(u + 5, v + 5) for u, v in split] + [(4, 9)]
    for name, edges, pairs in (("cube", cube, list(combinations(range(8), 2))),
                                ("bridged graph", bridge, list(product(range(5), range(5, 10))))):
        results = [check_virtual(edges, p, q) for p, q in pairs]
        print(name, "terminal pairs", len(pairs), "extremizers", sum(r[0] for r in results),
              "deficient", sum(r[1] for r in results))
    print(f"{check_count()} acyclic incidence counts")


if __name__ == "__main__":
    main()
