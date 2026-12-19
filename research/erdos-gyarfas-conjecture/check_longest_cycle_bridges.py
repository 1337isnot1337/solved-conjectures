"""Finite sanity check of the mixed-mark lemma and the one-exception criterion."""

from itertools import combinations, product


def configurations(n):
    """Keep one representative of each marked cycle up to dihedral symmetry."""
    for k in range(2, n // 2 + 1):
        for other in combinations(range(2, n - 1), k - 1):
            marks = (0,) + other
            gaps = tuple(b - a - 1 for a, b in zip(marks, other + (n,)))
            if min(gaps) < 1:
                continue
            if any(g[i:] + g[:i] < gaps for g in (gaps, gaps[::-1]) for i in range(k)):
                continue
            ends = [(a + 1, b - 1) for a, b in zip(marks, other + (n,))]
            choices = [
                [None] + [p for p in marks if (p - v) % n not in (1, n - 1)]
                for v in range(n) if v not in marks
            ]
            leaves = [v for v in range(n) if v not in marks]
            for targets in product(*choices):
                chords = {x: p for x, p in zip(leaves, targets) if p is not None}
                deficient = sum(a not in chords or b not in chords for a, b in ends)
                yield chords, deficient


def alternatives(n, chords):
    graph = [[(v - 1) % n, (v + 1) % n] for v in range(n)]
    for x, p in chords.items():
        graph[x].append(p)
        graph[p].append(x)

    def walk(path, visited):
        if len(path) < n:
            for w in graph[path[-1]]:
                if not visited & (1 << w):
                    yield from walk(path + (w,), visited | (1 << w))
        elif path[1] < path[-1] and 0 in graph[path[-1]]:
            used = []
            for u, v in zip(path, path[1:] + (0,)):
                if chords.get(u) == v:
                    used.append(v)
                if chords.get(v) == u:
                    used.append(u)
            if used:
                yield len(used), sum(used.count(p) == 1 for p in used)

    yield from walk((0,), 1)


def main():
    counts = [0, 0, 0, 0]
    for n in range(4, 12):
        for chords, deficient in configurations(n):
            counts[0] += 1
            best = min(alternatives(n, chords), default=None)
            if deficient <= 1:
                counts[1] += 1
                assert best, (n, chords, deficient)
            if best:
                counts[2] += 1
                assert best[1] >= 2, (n, chords, best)
                counts[3] += best[1] == 2
    print("cases, at most one deficient gap, alternate, minimum mixed two")
    print(*counts)


if __name__ == "__main__":
    main()
