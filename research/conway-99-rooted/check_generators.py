"""Classify the smallest dense subsets for translated 196/9 generators."""

from itertools import combinations, combinations_with_replacement
from collections import Counter


def possible(n, e):
    for degrees in combinations_with_replacement(range(n), n):
        if sum(degrees) != 2 * e or sum(d * d for d in degrees) > 2 * n * (n - 1):
            continue
        if any(d + d // 2 + 2 * (n - 1 - d) + (n - 1 - d) * (n - 2 - d) // 2 < e
               for d in degrees):
            continue
        yield degrees[::-1]


def labeled(degrees):
    n = len(degrees)
    adj = [set() for _ in degrees]

    def visit(i):
        if i == n:
            yield tuple(frozenset(r) for r in adj)
            return
        available = [j for j in range(i + 1, n) if len(adj[j]) < degrees[j]]
        need = degrees[i] - len(adj[i])
        for pick in combinations(available, need):
            # Future vertices of the same degree and with the same past can be exchanged.
            if any(l < j and l not in pick and degrees[l] == degrees[j] and adj[l] == adj[j]
                   for j in pick for l in available):
                continue
            adj[i].update(pick)
            for j in pick:
                adj[j].add(i)
            if (sum(degrees[j] for j in adj[i]) <= 2 * n - 2
                    and all(len(adj[k] & adj[l]) + (k in adj[l]) <= 2
                            for k, l in combinations(range(n), 2))):
                yield from visit(i + 1)
            for j in pick:
                adj[j].remove(i)
            adj[i].difference_update(pick)
    yield from visit(0)


def same(a, b):
    images = []

    def extend():
        i = len(images)
        if i == len(a):
            return True
        for j in range(len(b)):
            if len(a[i]) != len(b[j]) or j in images:
                continue
            if all((k in a[i]) == (m in b[j]) for k, m in enumerate(images)):
                images.append(j)
                if extend():
                    return True
                images.pop()
        return False
    return extend()


def shapes(n, e):
    for degrees in possible(n, e):
        seen = []
        for graph in labeled(degrees):
            if not any(same(graph, other) for other in seen):
                seen.append(graph)
                yield graph


if __name__ == "__main__":
    for n, e in ((8, 14), (10, 19)):
        count = Counter()
        for graph in shapes(n, e):
            signature = "".join(str(len(row)) for row in graph)
            print(signature, " ".join(f"{i}{j}" for i, j in combinations(range(n), 2)
                                      if i in graph[j]))
            count[signature] += 1
        print(n, e, sum(count.values()), dict(count))
