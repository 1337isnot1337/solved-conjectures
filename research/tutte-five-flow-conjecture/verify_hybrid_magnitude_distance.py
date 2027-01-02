#!/usr/bin/env python3
"""Replay magnitude editing and independent switches on physical cubic currents."""
from itertools import combinations, product


def stars_of(edges):
    stars = [[] for _ in range(1 + max(max(edge) for edge in edges))]
    for i, (u, v) in enumerate(edges):
        stars[u].append((i, 1))
        stars[v].append((i, -1))
    assert all(len(star) == 3 for star in stars)
    return stars


def gate_data():
    gates = {}
    for repeated, position, defect in product(range(1, 5), range(3), range(2)):
        currents = [repeated] * 3
        currents[position] = ((2 if defect else -2) * repeated) % 5
        gates[tuple(currents)] = (defect, position)
    return gates


GATES = gate_data()


def enumerate_rows(stars, defects):
    edges = 3 * len(stars) // 2
    row = [0] * edges
    rows = []
    choices = [[w for w, (d, _) in GATES.items() if d == (v in defects)]
               for v in range(len(stars))]

    def visit(v):
        if v == len(stars):
            rows.append(tuple(row))
            return
        for word in choices[v]:
            if any(row[e] and sign * current % 5 != row[e]
                   for (e, sign), current in zip(stars[v], word)):
                continue
            fresh = [e for e, _ in stars[v] if not row[e]]
            for (e, sign), current in zip(stars[v], word):
                row[e] = sign * current % 5
            visit(v + 1)
            for e in fresh:
                row[e] = 0

    visit(0)
    return rows


def inspect_row(row, stars):
    defects, singletons = set(), set()
    for v, star in enumerate(stars):
        word = tuple(sign * row[e] % 5 for e, sign in star)
        d, position = GATES[word]
        if d:
            defects.add(v)
        singletons.add(star[position][0])
    return defects, set(range(len(row))) - singletons


def check_edits(edges, row, other, stats):
    stars = stars_of(edges)
    old, _ = inspect_row(row, stars)
    new, _ = inspect_row(other, stars)
    exceptional = [i for i, (a, b) in enumerate(zip(row, other)) if b not in (a, -a % 5)]
    k = len(exceptional)
    if k > 2:
        return
    sign = [a != b for a, b in zip(row, other)]
    for bits in product(range(2), repeat=k):
        for i, bit in zip(exceptional, bits):
            sign[i] = bit
        majority = [sum(sign[e] for e, _ in star) >= 2 for star in stars]
        mixed = sum(len({sign[e] for e, _ in star}) == 2 for star in stars)
        cut = sum(majority[u] != majority[v] for u, v in edges)
        bound = len(old ^ new) + 2 * k
        assert cut <= mixed <= bound
        for shore in (False, True):
            # On a proper cubic shore, v - e counts components for a forest.
            sites = {i for i, value in enumerate(majority) if value == shore}
            neighbors = {v: [] for v in sites}
            for u, v in edges:
                if u in sites and v in sites:
                    neighbors[u].append(v)
                    neighbors[v].append(u)
            seen = set()
            forest = True
            for root in sites:
                if root in seen:
                    continue
                queue = [(root, -1)]
                while queue:
                    v, parent = queue.pop()
                    if v in seen:
                        forest = False
                        break
                    seen.add(v)
                    queue.extend((u, v) for u in neighbors[v] if u != parent)
                if not forest:
                    break
            if not forest:
                continue
            target = other if shore else tuple(-x % 5 for x in other)
            changed = {e for e, (a, b) in enumerate(zip(row, target)) if a != b}
            assert len(changed) <= 2 * bound + k
            if old == new and k:
                touched = {v for e in changed for v in edges[e]}
                assert all(sum(e in changed for e, _ in stars[v]) >= 2 for v in touched)
                assert len(touched) <= 4 * k - 2
            stats[0] += 1


def check_switches():
    # Alternating upper and lower circuits have an all-ordinary row.
    length = 32
    edges = [(2*i, 2*i+1) for i in range(length)]
    edges += [(2*i+j, 2*((i+1) % length)+j) for i in range(length) for j in range(2)]
    stars = stars_of(edges)
    seed = []
    for i, (u, _) in enumerate(edges):
        repeat = 1 if ((u // 2 + u % 2) % 2 == 0) else -1
        seed.append(((-2 if i < length else 1) * repeat) % 5)
    assert inspect_row(seed, stars)[0] == set()
    # A constant addition on three consecutive upper rim edges converts its
    # endpoint triples from ordinary to reciprocal, preserving the interior.
    for i in (length, length + 2, length + 4):
        seed[i] = (seed[i] + 2) % 5
    seed = tuple(seed)
    actual, repeated = inspect_row(seed, stars)
    defects = {0, 6}
    assert actual == defects and len(repeated) >= len(stars) // 2
    neighbors = [{x for e, _ in star for x in edges[e]} for star in stars]
    forbidden = set().union(*(neighbors[v] for v in defects))
    eligible = sorted(e for e in repeated if not (set(edges[e]) & forbidden))
    assert len(eligible) >= len(stars) // 2 - 12
    available = set(eligible)
    selected = []
    while available:
        e = min(available)
        selected.append(e)
        u, v = edges[e]
        near = neighbors[u] | neighbors[v]
        blocked = {f for f in available if set(edges[f]) & near}
        assert len(blocked) <= 9
        available -= blocked
    assert len(selected) >= 3
    checked = 0
    for size in range(min(4, len(selected)) + 1):
        for matching in combinations(selected, size):
            row = list(seed)
            for e in matching:
                row[e] = -2 * row[e] % 5
            if size <= 2:
                local_checks = [0]
                check_edits(edges, seed, row, local_checks)
                assert local_checks[0] > 0
            defect_set, new_repeated = inspect_row(row, stars)
            found = {e for e, (u, v) in enumerate(edges) if {u, v} <= defect_set}
            assert found == set(matching) and found <= new_repeated
            assert defect_set - {v for e in found for v in edges[e]} == actual
            for e in found:
                row[e] = 2 * row[e] % 5
            assert tuple(row) == seed
            checked += 1
    return len(selected), checked


def check_layers():
    edges = list(product(range(3), range(3, 6)))
    stars = stars_of(edges)
    n = len(stars)
    counts = [0] * (n + 1)
    forward = [0] * (n + 1)
    reverse = [0] * (n + 1)
    for k in range(n + 1):
        for defects in combinations(range(n), k):
            for row in enumerate_rows(stars, defects):
                sites, repeated = inspect_row(row, stars)
                counts[k] += 1
                forward[k] += sum(not (set(edges[e]) & sites) for e in repeated)
                reverse[k] += sum(set(edges[e]) <= sites for e in repeated)
    for k in range(n - 1):
        assert (n / 2 - 2 * k) * counts[k] <= forward[k] == reverse[k + 2]
        assert reverse[k + 2] <= (k + 2 - int(k + 2 < 4)) * counts[k + 2]
    return sum(counts)


def check_connectors():
    words = list(product(range(1, 5), repeat=3))
    for left in words:
        for right in words:
            accepted = False
            for scalar in range(1, 5):
                links = [(a + scalar * b) % 5 for a, b in zip(left, right)]
                if 0 in links:
                    continue
                for a, b, current in zip(left, right, links):
                    assert GATES[(-a % 5, -scalar * b % 5, current)][0] == 0
                    assert GATES[(a, scalar * b % 5, -current % 5)][0] == 0
                accepted = True
                break
            assert accepted
    return len(words) ** 2


def main():
    edges = list(combinations(range(4), 2))
    stars = stars_of(edges)
    rows = sum((enumerate_rows(stars, d) for d in (set(), {0, 1}, {2, 3})), [])
    stats = [0]
    for first, second in combinations(rows, 2):
        check_edits(edges, first, second, stats)
    assert stats[0] > 100
    size, checked = check_switches()
    print(f'{stats[0]} forest-shore edit comparisons; {check_layers()} layer rows; '
          f'{checked} implantations from a matching of size {size} on the 64-site prism; '
          f'{check_connectors()} three-connector boundary pairs restored')


if __name__ == '__main__':
    main()
