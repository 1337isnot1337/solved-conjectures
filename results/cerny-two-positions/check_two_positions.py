"""Finite cross-check of the two-position theorem, independent of its proof."""

from collections import deque
from itertools import combinations


def connected(n, letters):
    reached = {0}
    while True:
        new = reached.union(*(cycle for cycle in letters if reached.intersection(cycle)))
        if new == reached:
            return len(reached) == n
        reached = new


def families(n):
    # An inclusion-minimal connected family has at most n-1 supports.
    # A spanning tree can be covered by choosing one letter per edge.
    letters = list(combinations(range(n), 2))
    for i, j, k in combinations(range(n), 3):
        letters.extend(((i, j, k), (i, k, j)))
    for size in range(1, n):
        for family in combinations(letters, size):
            if connected(n, family) and all(
                not connected(n, family[:i] + family[i + 1 :]) for i in range(size)
            ):
                yield family


def distances(n, family, start):
    actions = []
    for cycle in family:
        perm = list(range(n))
        for x, y in zip(cycle, cycle[1:] + cycle[:1]):
            perm[x] = y
        actions.append(perm)
    dist = {start: 0}
    queue = deque([start])
    while queue:
        occupied = queue.popleft()
        for action in actions:
            after = frozenset(action[x] for x in occupied)
            if after not in dist:
                dist[after] = dist[occupied] + 1
                queue.append(after)
    return dist


def check(n):
    count = tests = 0
    pairs = list(combinations(range(n), 2))
    for family in families(n):
        count += 1
        for r in range(n - 1):
            for initial in combinations(range(n), n - r):
                dist = distances(n, family, frozenset(initial))
                for x, y in pairs:
                    tests += 1
                    if not any(d <= 2 * r and x in z and y in z for z, d in dist.items()):
                        raise AssertionError((family, initial, x, y))
    path = [(i, i + 1) for i in range(n - 1)]
    for r in range(n - 1):
        dist = distances(n, path, frozenset(range(r, n)))
        best = min(d for z, d in dist.items() if {0, 1} <= z)
        if best != 2 * r:
            raise AssertionError((n, r, best))
    return count, tests


if __name__ == "__main__":
    for n in range(2, 6):
        families_checked, cases = check(n)
        print(n, "states:", families_checked, "families,", cases, "routing tests")
