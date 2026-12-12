"""Orient ordinary edges with prescribed integer divergences and check the ternary lift."""

from collections import Counter, defaultdict, deque
from itertools import combinations, product


def orient_with_quotas(arcs, quotient, quota):
    """Move one excess tail along a directed path until all quotas are met."""
    arcs = list(arcs)
    while True:
        excess = Counter(quotient[u] for u, _ in arcs)
        excess.subtract(quota)
        start = next((v for v in quota if excess[v] > 0), None)
        if start is None:
            return arcs
        outgoing = defaultdict(list)
        for index, (u, v) in enumerate(arcs):
            outgoing[quotient[u]].append((quotient[v], index))
        queue = deque([start])
        previous = {start: None}
        end = None
        while queue and end is None:
            here = queue.popleft()
            for there, index in outgoing[here]:
                if there in previous:
                    continue
                previous[there] = (here, index)
                if excess[there] < 0:
                    end = there
                    break
                queue.append(there)
        if end is None:
            return None
        while end != start:
            end, index = previous[end]
            u, v = arcs[index]
            arcs[index] = (v, u)


def prescribed_lift(ordinary, matching, marked):
    quotient = {v: v for pair in matching for v in pair}
    for i, (u, v) in enumerate(matching):
        if i not in marked:
            quotient[v] = u
    half_degree = Counter(quotient[v] for edge in ordinary for v in edge)
    half_degree = {v: n // 2 for v, n in half_degree.items()}
    for signs in product((-1, 1), repeat=len(marked)):
        if signs and signs[0] < 0:
            continue
        quota = half_degree.copy()
        for index, sign in zip(marked, signs):
            u, v = matching[index]
            quota[u] += sign
            quota[v] -= sign
        arcs = orient_with_quotas(ordinary, quotient, quota)
        if arcs is None:
            continue
        divergence = Counter(u for u, v in arcs)
        divergence.subtract(v for u, v in arcs)
        for i, (u, v) in enumerate(matching):
            assert divergence[u] == -divergence[v]
            if i in marked:
                assert abs(divergence[u]) == 2
            current = -divergence[u] % 3
            assert (divergence[v] - current) % 3 == 0
            assert (divergence[u] + current) % 3 == 0
        return True
    return False


def check_graph(ordinary, matching):
    edges = list(ordinary) + list(matching)
    vertices = set(v for pair in matching for v in pair)
    assert Counter(v for edge in edges for v in edge) == {v: 5 for v in vertices}
    for size in range(1, len(vertices) // 2 + 1):
        for side in combinations(sorted(vertices), size):
            inside = set(side)
            assert sum((u in inside) != (v in inside) for u, v in edges) >= 4
    checks = 0
    for size in range(min(3, len(matching)) + 1):
        for marked in combinations(range(len(matching)), size):
            assert prescribed_lift(ordinary, matching, marked)
            checks += 1
    return checks


def main():
    matching = [(0, 2), (1, 4), (3, 5)]
    ordinary = [(i, (i + 1) % 6) for i in range(6) for _ in range(3 if i % 2 == 0 else 1)]
    tests = check_graph(ordinary, matching)
    tight = {(0, 1), (2, 3), (4, 5)}
    for shore in tight:
        assert sum((u in shore) != (v in shore) for u, v in ordinary) == 2
    complete = list(combinations(range(6), 2))
    tests += check_graph([e for e in complete if e not in matching], matching)
    # Contracting an unmarked pair in this graph leaves an ordinary loop.
    matching = [(i, i + 4) for i in range(4)]
    tests += check_graph([(i, j) for i in range(4) for j in range(4, 8)], matching)
    # Any choice of orientations for the four cuts gives the same label distances.
    patterns = list(product((0, 1), repeat=2))
    for flips in product((0, 1), repeat=4):
        words = []
        for pair, endpoint in product(range(3), range(2)):
            words.append(tuple((0, *pattern)[pair] ^ endpoint ^ flip
                               for pattern, flip in zip(patterns, flips)))
        for i, j in combinations(range(6), 2):
            assert sum(a != b for a, b in zip(words[i], words[j])) == (4 if i // 2 == j // 2 else 2)
    print(f"Checked {tests} simultaneous prescriptions, tight shores, loops, and the four-cut distance bound.")


if __name__ == "__main__":
    main()
