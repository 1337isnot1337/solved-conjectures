"""Exact splice, tight-shore lattice, and three-wire transfer checks."""

from collections import Counter
from itertools import combinations, permutations, product
from math import factorial

from verify_original_circular_puncture import divergence


def cut(edges, s):
    return [i for i, (u, v) in enumerate(edges) if (u in s) != (v in s)]


def cuts(vertices):
    vertices = sorted(vertices)
    for mask in range(1, (1 << len(vertices)) - 1):
        yield {v for i, v in enumerate(vertices) if mask & (1 << i)}


def trace_exists(vertices, edges, owners, boundary):
    """Solve internal currents on a tree after independent sign choices on its chords."""
    adjacency = {v: [] for v in vertices}
    for i, (u, v) in enumerate(edges):
        adjacency[u].append((v, i))
        adjacency[v].append((u, i))
    traversal = [min(vertices)]
    seen, tree = set(traversal), []
    for u in traversal:
        for v, i in adjacency[u]:
            if v not in seen:
                seen.add(v)
                traversal.append(v)
                tree.append((u, v, i))
    assert seen == vertices
    old = [0] * (max(vertices) + 1)
    for v, sign in zip(owners, boundary):
        old[v] += sign
    chords = sorted(set(range(len(edges))) - {i for _, _, i in tree})
    for values in product((-1, 1), repeat=len(chords)):
        b = old.copy()
        for i, sign in zip(chords, values):
            u, v = edges[i]
            b[u] += sign
            b[v] -= sign
        for u, v, _ in reversed(tree):
            if b[v] % 3 == 0:
                break
            b[u] += b[v]
        else:
            if b[traversal[0]] % 3 == 0:
                return True
    return False


def cap_fragment(edges, shore):
    internal = [(u, v) for u, v in edges if u in shore and v in shore]
    owners = [u if u in shore else v for u, v in edges if (u in shore) != (v in shore)]
    support = {frozenset(pair) for pair in combinations(range(7), 2)
               if trace_exists(shore, internal, owners, [-1 if j in pair else 1 for j in range(7)])}
    return internal, owners, support


def check_splices(n, graph, stats):
    vertices = set(range(n))
    assert min(len(cut(graph, s)) for s in cuts(vertices)) >= 4
    punctured = graph[:-1]
    assert graph[-1] == (0, n - 1)
    assert all(z % 3 == 0 for z in divergence(n, punctured, [1] * len(punctured)))
    finite = []
    for s in cuts(vertices):
        if 0 in s and n - 1 not in s and all(punctured[i][0] in s for i in cut(punctured, s)):
            finite.append((s, len(cut(graph, s))))
    assert min(c for _, c in finite) == 7
    shores = [s for s, c in finite if c == 7]
    source = frozenset.intersection(*(frozenset(s) for s in shores))
    sink = vertices - set.union(*shores)
    atoms = {}
    for v in vertices - set(source) - sink:
        key = tuple(i for i, s in enumerate(shores) if v in s)
        atoms.setdefault(frozenset(key), set()).add(v)
    levels = list(atoms)
    largest = 0
    for subset in range(1 << len(levels)):
        selected = [key for i, key in enumerate(levels) if subset & (1 << i)]
        if any(a <= b or b <= a for a, b in combinations(selected, 2)):
            continue
        incidences = [len(cut(graph, atoms[key])) for key in selected]
        assert all(c >= 4 and c % 2 == 0 for c in incidences)
        assert sum(incidences) <= 12
        largest = max(largest, len(selected))
        stats['antichains'] += 1
    stats[f'poset width {largest}'] += 1
    fragments = {}
    for left in shores:
        for part in (left, vertices - left):
            key = frozenset(part)
            if key not in fragments:
                inner, owners, types = cap_fragment(graph, part)
                assert all(len(cut(inner, x)) >= 2 for x in cuts(part))
                fragments[key] = inner, owners, types
    for x in shores:
        for y in shores:
            if not x < y:
                continue
            a, left, p = fragments[frozenset(x)]
            b, right, q = fragments[frozenset(vertices - y)]
            target = x | (vertices - y)
            seen = {}
            for perm in permutations(range(7)):
                pairs = tuple(sorted(zip(left, [right[j] for j in perm])))
                matched = any(frozenset(perm[j] for j in pair) in q for pair in p)
                if pairs in seen:
                    assert seen[pairs] == matched
                    continue
                seen[pairs] = matched
                sewn = a + b + list(pairs)
                assert min(len(cut(sewn, t)) for t in cuts(target)) >= 4
                assert trace_exists(target, sewn, [], []) == matched
                stats['distinct physical splices'] += 1
            stats['labeled splices'] += factorial(7)
    stats['tight seven-bonds'] += len(shores)


def orbit_count():
    labels = list(combinations(range(7), 2))
    total = 0
    for p in permutations(range(7)):
        cycles, seen = 0, set()
        for pair in labels:
            if pair in seen:
                continue
            cycles += 1
            while pair not in seen:
                seen.add(pair)
                pair = tuple(sorted((p[pair[0]], p[pair[1]])))
        total += 2 ** cycles
    assert total == factorial(7) * 1044

    ports = set(range(6))
    partitions = {min(tuple(side), tuple(sorted(ports - set(side))))
                  for side in combinations(range(6), 3)}
    histogram = Counter()
    for p in permutations(range(6)):
        unseen = set(partitions)
        cycles = 0
        while unseen:
            side = next(iter(unseen))
            cycles += 1
            while side in unseen:
                unseen.remove(side)
                mapped = {p[i] for i in side}
                side = min(tuple(sorted(mapped)), tuple(sorted(ports - mapped)))
        histogram[cycles] += 1
    assert histogram == {2: 144, 3: 330, 4: 170, 6: 45, 7: 30, 10: 1}
    assert sum(n * 2**(c + 1) for c, n in histogram.items()) == 38 * factorial(6)


def check_transfer(stats):
    matrices = []
    for mask in range(1 << 9):
        if mask.bit_count() < 6:
            continue
        rows = [(mask >> (3 * i)) & 7 for i in range(3)]
        for i, j in combinations(range(3), 2):
            assert (rows[i] | rows[j]).bit_count() >= 2
        if all(rows) and (rows[0] | rows[1] | rows[2]) == 7:
            assert any(all(rows[i] & (1 << p[i]) for i in range(3)) for p in permutations(range(3)))
            stats['Hall permutation tests'] += 1
        matrices.append(rows)
    for left, right in product(matrices, repeat=2):
        for i, j in combinations(range(3), 2):
            middle = left[i] | left[j]
            outputs = 0
            for k in range(3):
                if middle & (1 << k):
                    outputs |= right[k]
            assert all(outputs & ((1 << a) | (1 << b)) for a, b in combinations(range(3), 2))
        stats['dense matrix products'] += 1

    # Check Boolean gluing against full physical flows on two cyclic three-wire bands.
    shapes = ([(0, 1), (1, 2), (2, 0)], [(0, 1), (1, 2)], [(0, 1), (1, 2), (1, 2)])
    owner_sets = sorted(set(permutations((0, 0, 1, 1, 2, 2))) | set(permutations((0, 0, 0, 1, 2, 2))))
    fixtures = []
    for edges, owners in product(shapes, owner_sets):
        if not trace_exists({0, 1, 2}, edges, owners, [-1] * 3 + [1] * 3):
            continue
        rows = set()
        for i, j in product(range(3), repeat=2):
            signs = [1 if a == i else -1 for a in range(3)] + [-1 if b == j else 1 for b in range(3)]
            if trace_exists({0, 1, 2}, edges, owners, signs):
                rows.add((i, j))
        if not any(old == rows for _, _, old in fixtures):
            fixtures.append((edges, owners, rows))
    assert len(fixtures) > 5
    for edges, owners, cells in fixtures:
        if len(cells) < 6 or any(not any((i, j) in cells for j in range(3)) for i in range(3)):
            continue
        if any(not any((i, j) in cells for i in range(3)) for j in range(3)):
            continue
        matching = next(p for p in permutations(range(3)) if all((i, p[i]) in cells for i in range(3)))
        for signs in product((-1, 1), repeat=3):
            output = [0] * 3
            for i, j in enumerate(matching):
                output[j] = -signs[i]
            assert trace_exists({0, 1, 2}, edges, owners, list(signs) + output)
            stats['physical full permutation states'] += 1
    assert stats['physical full permutation states'] > 0
    for (left_edges, left, a), (right_edges, right, b) in product(fixtures, repeat=2):
        for p in permutations(range(3)):
            sewn = left_edges + [(u + 3, v + 3) for u, v in right_edges]
            sewn += [(left[j + 3], right[p[j]] + 3) for j in range(3)]
            ports = list(left[:3]) + [u + 3 for u in right[3:]]
            for i, k in product(range(3), repeat=2):
                complete = any((i, j) in a and (p[j], k) in b for j in range(3))
                signs = [1 if j == i else -1 for j in range(3)] + [-1 if j == k else 1 for j in range(3)]
                assert trace_exists(set(range(6)), sewn, ports, signs) == complete
                stats['physical transport queries'] += 1


def check_end_owners(stats):
    triples = ((0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (0, 1, 2))
    qualifying_ends, transports = set(), []
    # Enumerate the exact doubleton transport requirement, including sparse products.
    for mask in range(1 << 9):
        rows = [{j for j in range(3) if mask & (1 << (3 * i + j))} for i in range(3)]
        columns = [{i for i in range(3) if j in rows[i]} for j in range(3)]
        good_rows = {i for i, row in enumerate(rows) if len(row) >= 2}
        if all(len(rows[i] | rows[j]) >= 2 for i, j in combinations(range(3), 2)):
            transports.append(mask)
            for a, b in product(combinations(range(3), 2), repeat=2):
                assert any(j in rows[i] for i in a for j in b)
                stats['end doubleton routing tests'] += 1
        for owner_r, owner_c in product(triples, repeat=2):
            # Ports at the same site are interchangeable. Missing neighbors have one owner.
            if any(rows[i] != rows[j] and owner_r[i] == owner_r[j] for i, j in combinations(range(3), 2)):
                continue
            if any(columns[i] != columns[j] and owner_c[i] == owner_c[j] for i, j in combinations(range(3), 2)):
                continue
            if any(len({owner_c[j] for j in range(3) if j not in row}) > 1 for row in rows):
                continue
            if any(len({owner_r[i] for i in range(3) if i not in col}) > 1 for col in columns):
                continue
            stats['end owner patterns'] += 1
            if len(good_rows) >= 2:
                qualifying_ends.add(tuple(sum(1 << j for j in row) for row in rows))
            if len(good_rows) < 2:
                assert len(set(owner_r)) < 3 and len(set(owner_c)) < 3
                assert any(owner_r[i] == owner_r[j] and owner_c[a] == owner_c[b]
                           and not ({a, b} & (rows[i] | rows[j]))
                           for i, j in combinations(range(3), 2)
                           for a, b in combinations(range(3), 2))

    # Route the first branch and compute every remaining admissible column pair.
    # A contained two-by-two rectangle meets every allowed second-branch transport.
    rectangles = [sum(1 << (3 * i + j) for i in a for j in b)
                  for a, b in product(combinations(range(3), 2), repeat=2)]
    has_rectangle = [any(mask & rect == rect for rect in rectangles) for mask in range(512)]
    cross = [[sum(1 << (3 * i + j) for i, j in product(range(3), repeat=2)
                  if a & (1 << i) and b & (1 << j)) for b in range(8)] for a in range(8)]
    for left, right in product(qualifying_ends, repeat=2):
        reachable = [0] * 512
        pairs = [cross[a][b] for a, b in product(left, right)]
        for mask in range(1, 512):
            lowest = mask & -mask
            reachable[mask] = reachable[mask - lowest] | pairs[lowest.bit_length() - 1]
        assert all(has_rectangle[reachable[mask]] for mask in transports)
        stats['two-branch end sewings'] += len(transports) ** 2


def main():
    stats = Counter()
    for mult in ((2, 2, 2), (3, 3), (4, 2), (6,)):
        t = len(mult) + 1
        graph = []
        for i, d in enumerate(mult, 1):
            graph += [(0, i)] * d + [(i, t)] * d
        graph.append((0, t))
        check_splices(t + 1, graph, stats)
    # Without exclusion of the saturated four-cut, the seven-shore can have a bridge.
    graph = [(0, 2)] * 2 + [(0, 1)] + [(1, 2)] * 4 + [(0, 2)]
    assert min(len(cut(graph, s)) for s in cuts(set(range(3)))) == 4
    assert len(cut(graph, {0, 1})) == 7 and graph.count((0, 1)) == 1
    assert all(z % 3 == 0 for z in divergence(3, graph[:-1], [1] * 7))
    orbit_count()
    check_transfer(stats)
    check_end_owners(stats)
    print(', '.join(f'{count} {name}' for name, count in sorted(stats.items())))


if __name__ == '__main__':
    main()
