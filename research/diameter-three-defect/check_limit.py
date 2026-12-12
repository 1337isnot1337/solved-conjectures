"""Short paths and closed repeat walks in the plane-block construction."""

from collections import Counter, defaultdict
from itertools import count, product


def plane(q):
    vectors = [p for p in product(range(q), repeat=3)
               if next((a for a in p if a), 0) == 1]
    graph = defaultdict(set)
    for i, x in enumerate(vectors):
        for j, y in enumerate(vectors, len(vectors)):
            if sum(a * b for a, b in zip(x, y)) % q == 0:
                graph[i].add(j)
                graph[j].add(i)
    assert len(graph) == 2 * (q*q + q + 1)
    assert all(len(row) == q + 1 for row in graph.values())
    return graph


def repeats(graph, root):
    paths = Counter({root: 1})
    for u in graph[root]:
        paths[u] += 1
        for v in graph[u] - {root}:
            paths[v] += 1
            paths.update(graph[v] - {u})
    return {x: k - 1 for x, k in paths.items() if k > 1}


def check(q):
    block = plane(q)
    for x in block:
        row = repeats(block, x)
        assert len(row) == q*q and set(row.values()) == {q}
        twice = Counter()
        for y, a in row.items():
            for z, b in repeats(block, y).items():
                twice[z] += a * b
        assert twice.pop(x) == q**4
        assert len(twice) == q*q + q
        assert set(twice.values()) == {q*q * (q*q - q)}

    if q > 3:
        return

    # Attach fresh copies at the root and then each repeat partner.
    # Only the plane blocks meeting these vertices affect the fourth moment.
    graph = defaultdict(set)
    fresh = count(1)

    def attach(x):
        labels = {i: next(fresh) if i else x for i in block}
        for i, row in block.items():
            graph[labels[i]].update(labels[j] for j in row)

    r = q*q
    for _ in range(r):
        attach(0)
    row = repeats(graph, 0)
    for y in row:
        for _ in range(r - 1):
            attach(y)
    assert repeats(graph, 0) == row
    assert sum(row.values()) == q**5
    assert sum(a*a for a in row.values()) == q**6
    twice = Counter()
    for y, a in row.items():
        partners = repeats(graph, y)
        assert sum(partners.values()) == q**5
        for z, b in partners.items():
            twice[z] += a * b
    fourth = sum(k*k for k in twice.values())
    assert fourth == q**4 * (r * (q**6 - q**5 + q**3) + 2*r*(r-1)*q**4)
    assert fourth <= 3*q**12

    # One connector, a fresh plane and both orders of the two steps.
    end = next(fresh)
    graph[0].add(end)
    graph[end].add(0)
    attach(end)
    for y in repeats(graph, end):
        assert sum(repeats(graph, x).get(y, 0) for x in graph[0]) == q
        assert sum(row.get(x, 0) for x in graph[y]) == 0
    print(f"q={q}: {len(row)} partners, weighted returns {fourth}")


if __name__ == "__main__":
    for order in (2, 3, 5):
        check(order)
    print("All plane checks and both finite neighborhoods passed.")
