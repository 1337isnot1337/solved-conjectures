"""Degree-three reduction in TOURNAMENT.md. Python 3.8+."""

from functools import lru_cache
from itertools import combinations, permutations, product

COLORS = (0, 1, 2)


def profiles(old, bound):
    # At most one exterior excess can be positive. A positive
    # excess of a forces both others to be at most -a. Values
    # beyond +/-6 are indistinguishable for internal balances.
    for j in COLORS:
        for a in range(7):
            if j == old and a > bound:
                continue
            e = [-a] * 3
            e[j] = a
            e[old] = min(e[old], bound)
            yield tuple(e)


def minimal(masks):
    # Fewer remaining choices is worse. Keep only the worst cases.
    result = []
    for mask in masks:
        if any((other & mask) == other for other in result):
            continue
        result = [other for other in result if (other & mask) != mask]
        result.append(mask)
    return result


def lifts(types, old):
    # x beats y. A type 0 vertex beats x alone, type 1 beats y alone,
    # type 2 loses to both.
    for a, b, spare in permutations(COLORS):
        for change in range(-1, len(types)):
            new = list(old)
            if change >= 0:
                if old[change] == spare:
                    continue
                new[change] = spare
            if sum(t != 0 and c == a for t, c in zip(types, new)) > 1:
                continue
            if sum(t != 1 and c == b for t, c in zip(types, new)) > 1:
                continue
            yield new + [a, b]


def row_check(types, edges, old):
    n = len(types)
    choices = list(lifts(types, old))
    wins = [
        [b for a, b in edges if a == u] + ([n + t] if t < 2 else [])
        for u, t in enumerate(types)
    ]
    limits = [
        [sum(1 if c[w] != c[u] else -1 for w in wins[u]) for c in choices]
        for u in range(n)
    ]

    @lru_cache(None)
    def masks(u, bound):
        return minimal(
            sum(1 << i for i, c in enumerate(choices) if e[c[u]] <= limits[u][i])
            for e in profiles(old[u], bound)
        )

    def passes(changed):
        possible = [(1 << len(choices)) - 1]
        for u in range(n):
            b = sum(1 if old[v] != old[u] else -1 for a, v in changed if a == u)
            possible = minimal(x & y for x in possible for y in masks(u, b))
            if 0 in possible:
                return False
        return True

    return passes


def find_flips(types, edges):
    tests = [
        row_check(types, edges, old)
        for old in product(COLORS, repeat=len(types))
        if old[0] == 0 and next((c for c in old if c), 1) == 1
    ]
    for size in range(4):
        for reversed_edges in combinations(sorted(edges), size):
            changed = edges.difference(reversed_edges)
            changed.update((b, a) for a, b in reversed_edges)
            if all(test(changed) for test in tests):
                return reversed_edges
    raise AssertionError((types, edges))


def check(common):
    types = (0,) * (3 - common) + (1,) * (2 - common) + (2,) * common
    L = range(len(types))
    pairs = tuple(combinations(L, 2))
    relabel = [p for p in permutations(L) if all(types[p[i]] == types[i] for i in L)]
    seen = set()
    counts = [0] * 4
    for bits in product((0, 1), repeat=len(pairs)):
        if bits in seen:
            continue
        edges = {(a, b) if bit else (b, a) for bit, (a, b) in zip(bits, pairs)}
        counts[len(find_flips(types, edges))] += 1
        for p in relabel:
            seen.add(tuple(int((p[a], p[b]) in edges) for a, b in pairs))
    if len(seen) != 2 ** len(pairs):
        raise AssertionError("Orientation count")
    print(
        "Common successors",
        common,
        "labelled",
        len(seen),
        "representatives by number of flips",
        counts,
        flush=True,
    )


if __name__ == "__main__":
    for common in range(3):
        check(common)
