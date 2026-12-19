"""Check the five-triple degree bound using six-set subdivisions only."""

from itertools import combinations


POINTS = range(1, 16)
EDGES = list(combinations(range(16), 2))
FULL = sum(1 << i for i in POINTS)
SCORE = (12, -18, -8, -3, 0)


def cuts(colors):
    pairs = [[] for _ in POINTS]
    assert len(colors) == len(EDGES)
    for (a, b), color in zip(EDGES, colors):
        assert 1 <= color <= 15
        pairs[color - 1].append((1 << a) | (1 << b))
    rooted, ordinary = set(), set()
    for row in pairs:
        assert len(row) == 8 and sum(row) == FULL + 1
        assert not any(a & b for a, b in combinations(row, 2))
        assert row[0] & 1
        rooted.update((row[0] ^ 1) + e for e in row[1:])
        ordinary.update(map(sum, combinations(row[1:], 3)))
    return rooted, ordinary


def anchors(colors):
    rooted, ordinary = cuts(colors)
    triples = {sum(1 << i for i in t) for t in combinations(POINTS, 3)}
    good = sorted(triples - rooted)
    splits = {}
    for a, b in combinations(good, 2):
        if not a & b:
            splits.setdefault(a | b, []).append((a, b))
    for a in good:
        rem = FULL ^ a
        partners = {s ^ a for s in ordinary if s & a == a}
        counts = [0] * 5
        for s, left in splits.items():
            if s & a or s > rem ^ s:
                continue
            right = splits.get(rem ^ s, ())
            if not right:
                continue
            sides = []
            for choices in (left, right):
                freq = [0, 0, 0]
                for b, c in choices:
                    freq[(b in partners) + (c in partners)] += 1
                sides.append(freq)
            for i, p in enumerate(sides[0]):
                for j, q in enumerate(sides[1]):
                    counts[i + j] += p * q
        assert all(x % 3 == 0 for x in counts)
        yield a, tuple(x // 3 for x in counts)


def score(counts):
    return sum(a * b for a, b in zip(counts, SCORE))


def examples():
    yield "binary", [a ^ b for a, b in EDGES]
    yield "cyclic", [b if not a else 1 + (a + b - 2) * 8 % 15 for a, b in EDGES]
    # NOELOO6's score40-trap.json at 94729409, colors numbered from 1.
    yield "Sharp40", [
        13, 14, 15, 10, 12, 11, 2, 8, 1, 3, 4, 5, 6, 7, 9,
        12, 8, 9, 15, 7, 10, 3, 6, 4, 2, 14, 1, 5, 11,
        9, 3, 8, 4, 1, 2, 7, 5, 15, 13, 11, 6, 10,
        2, 5, 6, 14, 11, 10, 7, 3, 1, 4, 13, 12,
        14, 13, 4, 7, 12, 6, 11, 8, 5, 1, 15,
        1, 3, 6, 11, 2, 9, 4, 7, 10, 13,
        5, 9, 2, 10, 8, 15, 3, 12, 14,
        13, 15, 9, 12, 6, 8, 11, 7,
        14, 12, 1, 10, 15, 4, 5,
        8, 5, 9, 13, 3, 4,
        13, 11, 14, 15, 1,
        7, 10, 14, 6,
        12, 2, 3,
        9, 2,
        8,
    ]


if __name__ == "__main__":
    for name, colors in examples():
        data = list(anchors(colors))
        a, counts = min(data, key=lambda row: score(row[1]))
        total = tuple(map(sum, zip(*(row for _, row in data))))
        assert sum(total) % 5 == 0
        print(name, len(data), total, score(total), (score(total) + 59) // 60)
        print("minimum", tuple(i for i in POINTS if a >> i & 1), counts, score(counts))
