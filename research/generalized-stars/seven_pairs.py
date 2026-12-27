"""Check both extra constructions for the rank-seven split pair (3, 4).

Each triple lists the three within-group sums, in the order of group sizes.
Every tuple of sums has exactly n^4 preimages modulo n. A group with at
least one unfixed coordinate can still realize any sum.
"""

from collections import defaultdict
from itertools import permutations, product


def pair_classes(a, b):
    """Groups of sizes 3, 2, 2. Both pair sums lie in a common subclass."""
    k = min(a, b)
    for start in range(0, a * b, b):
        for j in range(b // k):
            pairs = range(start + j * k, start + (j + 1) * k)
            yield from product(range(start, start + b), pairs, pairs)


def triple_classes(a, b):
    """Groups of sizes 3, 3, 1. The singleton has a larger class."""
    for j in range(a // b):
        triples = range(j * b, (j + 1) * b)
        yield from product(triples, triples, range(j * a, (j + 1) * a))


def orders(sizes):
    """Distinct group orders cover every coordinate permutation."""
    labels = [i for i, s in enumerate(sizes) for _ in range(s)]
    for order in sorted(set(permutations(labels))):
        tests = set()
        for split in (3, 4):
            tail = order[split:]
            fixed = tuple(i for i in range(3) if i not in tail)
            for at, i in enumerate(tail, start=split + 1):
                if tail.count(i) == 1:
                    tests.add((fixed, i, split, at))
        yield tests


def check(sums, tests, a, b, n, target):
    rows = set(sums)
    if 2 * len(rows) < target or any(not 0 <= x < n for row in rows for x in row):
        raise ValueError((a, b, n, "size or alphabet"))
    # A singleton coordinate in the suffix is a translate of its group sum.
    # Compute the exact conditional supports for those tests.
    widths = {}
    for fixed, i in {(f, j) for f, j, _, _ in set.union(*tests)}:
        fibres = defaultdict(set)
        for row in rows:
            fibres[tuple(row[j] for j in fixed)].add(row[i])
        widths[fixed, i] = max(map(len, fibres.values()))
    for choices in tests:
        if not any(widths[fixed, i] <= (b if split == 4 else a if at == 4 else a * b)
                   for fixed, i, split, at in choices):
            raise ValueError((a, b, n, choices))


def main():
    pairs = list(orders((3, 2, 2)))
    triples = list(orders((3, 3, 1)))
    families = total = 0
    for a, b in product(range(2, 10), repeat=2):
        n = a * b + 1
        check(pair_classes(a, b), pairs, a, b, n, a * b**2 * min(a, b))
        families += 1
        total += len(pairs)
        if a >= b:
            n = max(n, a * (a // b))
            check(triple_classes(a, b), triples, a, b, n, a**2 * b)
            families += 1
            total += len(triples)
    print(f"{families} constructions, {total} group orders")


if __name__ == "__main__":
    main()
