"""Small checks of the incidence and separation argument. Standard library only."""

from collections import Counter, defaultdict
from itertools import combinations, product


def arithmetic_lines():
    # Tiny digit sphere, testing the growing-line construction independently.
    r, k, m = 5, 4, 5
    base = 4 * r * m
    spheres = defaultdict(list)
    for v in product(range(m), repeat=k):
        spheres[sum(i * i for i in v)].append(sum(b * base**j for j, b in enumerate(v)))
    slopes = max(spheres.values(), key=len)
    assert all((h * x + j * y) % (h + j) or (h * x + j * y) // (h + j) not in slopes
               for h in range(1, r) for j in range(1, r + 1 - h)
               for x, y in combinations(slopes, 2))
    return [frozenset((i, a + i * b) for i in range(1, r + 1))
            for a in range(1, 9) for b in slopes]


def line_graph(lines):
    neighbors = [set() for _ in lines]
    for i, j in combinations(range(len(lines)), 2):
        common = lines[i] & lines[j]
        assert len(common) <= 1
        if common:
            for h in neighbors[i] & neighbors[j]:
                assert common <= lines[h], "Berge triangle"
            neighbors[i].add(j)
            neighbors[j].add(i)
    return neighbors


def connected_after_deletion(indices, graph):
    for i in indices:
        remaining = indices - {i}
        if not remaining:
            continue
        reached = {min(remaining)}
        while True:
            new = set().union(*(graph[j] for j in reached)) & remaining - reached
            if not new:
                break
            reached.update(new)
        if reached != remaining:
            return False
    return True


def inspect(indices, lines, graph):
    disjoint = [(i, j) for i, j in combinations(indices, 2) if j not in graph[i]]
    common = [len(graph[i] & graph[j] & indices) for i, j in disjoint]
    if 0 in common:
        return None
    r = len(lines[0])
    degree = Counter(p for i in indices for p in lines[i])
    two = Counter(frozenset([a, b]) for i, j in combinations(indices, 2)
                  if j in graph[i] for a in lines[i] - lines[j] for b in lines[j] - lines[i])
    bound = max(two.values(), default=0)
    heavy = {p for p in degree if degree[p] >= max(2, r * bound + 1)}
    for a in heavy:
        for i in indices:
            assert a in lines[i] or any(a in lines[j] for j in graph[i] & indices)
    if len(heavy) >= 2:
        assert any(heavy <= lines[i] for i in indices)
    survives = connected_after_deletion(indices, graph)
    if survives:
        assert len(heavy) <= max([1] + common)
    major = [i for i in indices if lines[i] & heavy]
    rare = indices - set(major)
    nonheavy = [p for p, d in degree.items() if d >= 2 and p not in heavy]
    assert all(sum(p in lines[i] for i in major) <= 1 for p in nonheavy)
    assert sum(degree[p] for p in nonheavy) <= 2 * r * len(rare)
    return len(heavy), survives


def check():
    example = arithmetic_lines()
    line_graph(example)
    print("Digit-sphere lines:", len(example), flush=True)
    # A small arithmetic line system with disjoint pairs and four-line cycles.
    lines = [frozenset((i, a + b * i) for i in range(3))
             for a in range(4) for b in (0, 1, 3)]
    graph = line_graph(lines)
    stats = Counter()
    for mask in range(1, 1 << len(lines)):
        indices = {i for i in range(len(lines)) if mask >> i & 1}
        result = inspect(indices, lines, graph)
        if result is not None:
            stats[result] += 1
    assert stats[0, True] and stats[0, False]
    print("Families of diameter at most two in the line graph:", dict(stats))
    # A control with three heavy pencils. Deleting the central line disconnects it.
    fan = [frozenset(range(3))]
    for i, j in product(range(3), range(4)):
        fan.append(frozenset([i, (i, j, 0), (i, j, 1)]))
    assert inspect(set(range(len(fan))), fan, line_graph(fan)) == (3, False)
    # A control that must fail linear-triangle testing.
    try:
        line_graph([{0, 1, 3}, {1, 2, 4}, {0, 2, 5}])
    except AssertionError as error:
        assert str(error) == "Berge triangle"
    else:
        raise AssertionError("Missed a triangle")


if __name__ == "__main__":
    check()
