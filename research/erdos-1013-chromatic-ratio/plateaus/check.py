"""Finite checks for the shared-test obstruction. Run with assertions enabled."""

from itertools import combinations, product


def pentagon():
    # Test families are multisets of the five open neighborhoods.
    vertices = range(5)
    colors = set(range(3))
    edges = [(v, (v + 1) % 5) for v in vertices]
    neighbors = [{(v - 1) % 5, (v + 1) % 5} for v in vertices]
    proper = [f for f in product(colors, repeat=5)
              if all(f[u] != f[v] for u, v in edges)]
    assert len(proper) == 30
    inputs = []
    for f in proper:
        lists = [colors - {f[y] for y in neighbors[x]} for x in vertices]
        for size in [1, 2]:
            for palette in combinations(colors, size):
                inputs.append((size, palette, lists))

    passed = 0
    total = 0
    for weights in product(range(3), repeat=5):
        selected = [x for x in vertices for _ in range(weights[x])]
        q = len(selected)
        cover = [sum(weights[y] for y in neighbors[x]) for x in vertices]
        for size, threshold in product([1, 2], [1, 2, 3]):
            total += 1
            for r, palette, lists in inputs:
                if r != size:
                    continue
                # Reachable vectors of loads strictly below the threshold.
                possible = {(0,) * size}
                for x in selected:
                    possible = {
                        tuple(count + (a == c) for count, a in zip(load, palette))
                        for load in possible for c in lists[x]
                        if c not in palette or load[palette.index(c)] + 1 < threshold
                    }
                if possible:
                    break
            else:
                passed += 1
                if size == 1:
                    assert min(weights) >= threshold
                multiplicity = (3 - size) * threshold
                assert min(cover) >= multiplicity
                # h(2)=2 and h(1)=1. Check the sampling inequality in integers.
                for j in [1, 2]:
                    assert 5 * (q - multiplicity) ** j >= (3 - j) * q**j
                    uncovered = sum(
                        5 - len(set().union(*(neighbors[x] for x in sample)))
                        for sample in product(selected, repeat=j)
                    )
                    assert (3 - j) * q**j <= uncovered
                    assert uncovered <= 5 * (q - multiplicity) ** j
    assert 0 < passed < total
    print(f"Pentagon: {total} multiset, palette-size and load triples, {passed} pass")


def matchings():
    # Three disjoint edges, four tests, three colors, two required colors,
    # at most one omission per required color. Compare the two formulations.
    positions = range(4)
    words = list(product(range(2), repeat=4))
    pairs = list(combinations(positions, 2))
    colors = range(3)
    colorings = list(product([(x, y) for x in colors for y in colors if x != y],
                             repeat=3))
    forced = 0
    for rows in product(words, repeat=3):
        hits = [{p for p, (i, j) in enumerate(pairs) if row[i] == row[j]}
                for row in rows]
        cover = any(all(a in h or b in h for h in hits)
                    for a, b in combinations(range(len(pairs)), 2))
        for f in colorings:
            visible = [set() for _ in colors]
            for row, (x, y) in zip(rows, f):
                for i, bit in enumerate(row):
                    visible[y if bit else x].add(i)
            if sum(len(v) >= 3 for v in visible) < 2:
                failure = True
                break
        else:
            failure = False
        assert cover == failure
        forced += not failure
    assert 0 < forced < len(words)**3
    print(f"Matching: {len(words)**3} systems, {forced} force two colors")


if __name__ == "__main__":
    pentagon()
    matchings()
