"""Finite checks of the rectangle, covering and switching arguments.

No external dependencies. Use Python 3.11 or later with assertions enabled.
"""
from collections import Counter
from itertools import combinations, permutations, product
from math import comb


def reduced_squares(n):
    """Generate all squares with their first rows and columns in natural order."""
    data = tuple(range(n))

    def extend(rows):
        if len(rows) == n:
            yield tuple(rows)
            return
        for row in permutations(data):
            if row[0] == len(rows) and all(
                row[j] != old[j] for old in rows for j in data
            ):
                yield from extend(rows + [row])

    yield from extend([data])


def bits(x):
    while x:
        yield (x & -x).bit_length() - 1
        x &= x - 1


def inspect(square):
    n = len(square)
    labels = range(n)
    all_labels = (1 << n) - 1
    triples = [(i, j, square[i][j]) for i in labels for j in labels]
    image = [dict() for _ in range(3)]
    for i in range(3):
        for t in triples:
            key = t[(i+1) % 3], t[(i+2) % 3]
            assert key not in image[i]
            image[i][key] = t[i]

    def outputs(i, a, b):
        found = 0
        for x in bits(a):
            for y in bits(b):
                found |= 1 << image[i][x, y]
        return found

    # The hypergeometric formula, for each fixed nonempty set of rows.
    s = n
    for a in range(1, 1 << n):
        counts = Counter()
        for b in range(1 << n):
            covered = outputs(2, a, b)
            counts[b.bit_count()] += n - covered.bit_count()
            if covered == all_labels:
                s = min(s, max(a.bit_count(), b.bit_count()))
        for b in range(n+1):
            assert counts[b] == n * comb(n - a.bit_count(), b)

    # Enumerate every minimal cover and test all three orientations.
    entries = [sum(1 << (i*n + x) for i, x in enumerate(t)) for t in triples]
    full = (1 << (3*n)) - 1
    largest = total = 0
    for selected in range(1, 1 << len(entries)):
        once = many = 0
        for j in bits(selected):
            many |= once & entries[j]
            once |= entries[j]
        if once != full or any(not entries[j] & ~many for j in bits(selected)):
            continue
        total += 1
        size = selected.bit_count()
        largest = max(largest, size)
        parts = [(many >> (i*n)) & all_labels for i in range(3)]
        excess = 3*n - many.bit_count() - size
        assert excess >= 0
        for i in range(3):
            target = outputs(i, parts[(i+1) % 3], parts[(i+2) % 3])
            assert n - target.bit_count() <= parts[i].bit_count() + excess

    # Every triple of sets covering the three opposite classes.
    masks = range(1, 1 << n)
    cores = 0
    for parts in product(masks, repeat=3):
        if any(outputs(i, parts[(i+1) % 3], parts[(i+2) % 3]) != all_labels
               for i in range(3)):
            continue
        cores += 1
        assert largest >= 3*n - sum(x.bit_count() for x in parts)
    return s, largest, total, cores


def switches(adj):
    """Count ordered forward and reverse switches separately, for each edge."""
    n = len(adj)
    labels = range(n)
    matchings = [p for p in permutations(labels) if all(p[i] in adj[i] for i in labels)]
    assert matchings
    outside = [sum(j not in row for row in adj) for j in labels]
    c = max(outside + [n-len(row) for row in adj])
    through = Counter()
    forward = Counter()
    reverse = Counter()
    for p in matchings:
        for x in labels:
            through[x, p[x]] += 1
            for u, v, w in permutations(set(labels) - {x}, 3):
                if (p[u] in adj[x] and p[v] in adj[u] and
                        p[w] in adj[v] and p[x] in adj[w]):
                    forward[x, p[x]] += 1
            for y in adj[x] - {p[x]}:
                r = p.index(y)
                for u in labels:
                    if u in (x, r) or p[u] not in adj[r]:
                        continue
                    for v in labels:
                        if v not in (x, r, u) and p[v] in adj[u] and p[x] in adj[v]:
                            reverse[x, y] += 1
    if n > 2*c:
        assert all(value * (n-2*c) <= len(matchings) for value in through.values())
    assert forward == reverse
    return len(matchings), sum(forward.values())


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    for n, number in [(2, 1), (3, 1), (4, 4)]:
        data = [inspect(L) for L in reduced_squares(n)]
        assert len(data) == number
        print("order", n, "reduced", number, "worst side", max(v[0] for v in data),
              "least largest cover", min(v[1] for v in data),
              "minimal covers", sum(v[2] for v in data),
              "covering triples of sets", sum(v[3] for v in data))

    models = 0
    matchings = rotations = 0
    for n in (4, 5, 6):
        for deleted in (0, 1, 2):
            adj = [set(range(n)) - {(i+j) % n for j in range(deleted)} for i in range(n)]
            if deleted == 1:
                adj[0].discard(2)  # include a nonregular graph
            m, r = switches(adj)
            models += 1
            matchings += m
            rotations += r
    print("graphs", models, "perfect matchings", matchings, "forward rotations", rotations)


if __name__ == "__main__":
    main()
