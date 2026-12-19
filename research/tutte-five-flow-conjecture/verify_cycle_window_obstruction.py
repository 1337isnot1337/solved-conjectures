"""Exact finite checks for the overlapping five-flow window construction."""

from collections import Counter
from itertools import combinations, permutations, product


UNITS = range(1, 5)


def interval_counts(length):
    counts = Counter()
    for left, right in product(UNITS, repeat=2):
        for inner in product(range(5), repeat=length - 1):
            edges = (left, *inner, right)
            spoke_holes = [2 * i for i in range(length) if edges[i] == edges[i + 1]]
            rim_holes = [2 * i + 1 for i, value in enumerate(inner) if value == 0]
            holes = tuple(sorted(spoke_holes + rim_holes))
            zero_spokes = len(spoke_holes)
            counts[holes] += 4**zero_spokes * 3 ** (length - zero_spokes)
    return counts


def pairings(labels):
    if not labels:
        yield ()
        return
    first, *other = labels
    for i, partner in enumerate(other):
        for rest in pairings(other[:i] + other[i + 1 :]):
            yield ((first, partner), *rest)


def main():
    tables = {}
    patterns = 0
    for length in range(1, 7):
        counts = tables[length] = interval_counts(length)
        assert counts[()] == 4 * 9**length
        assert sum(counts.values()) == (4 ** (2 * length + 2) + 4) // 5
        for holes, total in counts.items():
            if not holes:
                continue
            first = min(holes) // 2
            last = (max(holes) + 1) // 2
            width = last - first + 1
            relative = tuple(position - 2 * first for position in holes)
            assert total == 9 ** (length - width) * tables[width][relative]
            patterns += 1

    for left, right in product(UNITS, repeat=2):
        assert any(p[0] != left and p[-1] != right for p in permutations(UNITS))

    arrangements = list(pairings(list(range(6))))
    assert len(arrangements) == 15
    original = arrangements[0]
    counts = Counter()
    for word in product(UNITS, repeat=6):
        if sum(word) % 5 or all((word[a] + word[b]) % 5 for a, b in original):
            continue
        for arrangement in arrangements:
            if all((word[a] + word[b]) % 5 for a, b in arrangement):
                counts[arrangement] += 1
    assert counts[original] == 0 and len(counts) == 14
    for a, b in combinations(arrangements, 2):
        if len(set(original) & set(a)) == len(set(original) & set(b)):
            assert counts[a] == counts[b]

    print(f"{patterns} nonempty interval hole patterns through length six")
    print(f"{len(counts)} other pairings pass the six-port marginal")


if __name__ == "__main__":
    main()
