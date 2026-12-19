"""Reproduce the local calculations in MIXED-TRIANGLE-PENTAGON-FACTOR.md."""

from itertools import combinations_with_replacement, product


ROWS = {
    "P": {2, 5}, "Q": {3, 4}, "T": {2, 3},  # P, Q denote P_1, P_2
    "A": {2, 5, 6, 7}, "B": {3, 4, 6, 7, 8}, "C": {4, 5, 7, 8},
    "D": set(range(4, 9)), "E": set(range(6, 12)), "F": set(range(4, 12)),
}


def check_blocks():
    def paths(pairs, start, end):
        adj = [set() for _ in range(5 + 3 * len(pairs))]

        def edge(x, y):
            adj[x].add(y)
            adj[y].add(x)

        for x in range(5):
            edge(x, (x + 1) % 5)
        for i, (u, v) in enumerate(pairs):
            a = 5 + 3 * i
            edge(a, a + 1)
            edge(a, a + 2)
            edge(a + 1, a + 2)
            edge(a, u)
            edge(a + 1, v)

        def visit(x, used):
            if x == end:
                yield len(used)
            else:
                for y in adj[x] - used:
                    yield from visit(y, used | {y})

        return set(visit(start, {start}))

    for i, j, label in [(3, 4, "A"), (1, 3, "B"), (1, 4, "B"), (1, 7, "C"),
                        (3, 7, "D"), (4, 7, "D")]:
        assert paths([(0, 2)], i, j) == ROWS[label]
    for i, j, label in [(7, 10, "E"), (4, 7, "F"), (4, 10, "F")]:
        assert paths([(0, 2), (1, 3)], i, j) == ROWS[label]


def sums(word):
    values = {0}
    for row in word:
        values = {i + j for i in values for j in ROWS[row]}
    return values


def check_returns():
    for x in ROWS.values():
        assert max(b - a for a, b in zip(sorted(x), sorted(x)[1:])) <= 3
    for word in combinations_with_replacement("QTBC", 2):
        s = sums(word)
        assert len(s) == max(s) - min(s) + 1 >= 3

    # All potential interval misses. Adding six to s decreases its largest
    # possible shortfall by three, so s = 0..9 suffices for the ceiling test.
    cases = set()
    for s in range(10):
        for w in range(2 + (s + 5) // 6):
            for a, b, f in product(range(4), repeat=3):
                for h in range(1, 5):
                    if 2 * h < 3 * w - s - 2 * a - b - 3 * f and (2*s+w+b-h) % 4 == 0:
                        cases.add((s, w, a, b, f, h))
    assert cases == {(0, 1, 0, 0, 0, 1), (1, 2, 0, 1, 0, 1)}

    # At most one small-gap row. Use the proved bounds on plain runs.
    misses = set()
    for plain in range(13):
        for start, other in product(("", "A", "C"), ("", "T", "Q", "B")):
            word = start + other + "P" * plain
            if len(word) < 2 or sum(c in "TCQB" for c in word) > 1:
                continue
            links = max(0, plain + word.count("Q") - 1 - word.count("T"))
            if links // 6 > word.count("Q"):
                continue
            if not any((v & (v - 1)) == 0 for v in sums(word)):
                misses.add(word)
    assert misses == {"PPP", "PPPPPP", "QPPPP", "Q" + "P"*9, "TPP", "ATP", "CP"}
    print("Short misses", *sorted(misses), "(Q denotes P_2)")

    for i, j, targets in [(5, 3, (16, 16, 16)), (6, 3, (None, 16)), (6, 5, (8, 8)),
                          (10, 3, (32, 32, 32)), (10, 5, (16, 16, 32)), (10, 6, (16, 16, 16))]:
        for w, target in enumerate(targets, 1):
            if target is not None:
                assert target in sums("Q" * w + "P" * (i - j + 2 - w))

    # On the middle cycle through a final triangle, a miss would require
    # a preceding power equal to 2(r+s).
    for s, b, w_max in ((0, 0, 2), (1, 1, 3)):
        for w in range(1, w_max + 1):
            for h in range(1, 5):
                if 2 * h < 3 * w - s - b and (2*s+w+b-h) % 4 == 0:
                    assert w + b - h == 2 * s


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions for this check.")
    check_blocks()
    check_returns()
    print("Block paths, intervals and return comparisons passed")
