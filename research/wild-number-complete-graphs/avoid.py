"""Replay the additional sufficient conditions for #155. Python 3.10+."""
from collections import Counter
from itertools import combinations

from anchor import EDGES, POINTS, cuts, examples
from extensions import cut_table, cut_test


def new_tests(points, doubles, lookup, blocks):
    """Return applicable tests. The seven-set must have no tripled colour."""
    h = sum(m & 1 for m in doubles.values())
    d = len(doubles) - h
    left = [e for e in combinations(points, 2)
            if lookup[e] not in doubles or doubles[lookup[e]] & 1]
    degrees = {v: sum(v in e for e in left) for v in points}
    seq = sorted(degrees.values(), reverse=True)

    def crosses(a, e):
        u, v = e
        return ((a >> u) ^ (a >> v)) & 1

    def excluded(pair):
        return any(crosses(a, pair) and sum(crosses(a, e) for e in left) == 9 - d
                   for a in blocks)

    if h == 2 and seq == [3, 3, 2, 2, 2, 2]:
        pair = tuple(v for v in points if degrees[v] == 3)
        if (sum(not crosses(a, pair) for a in blocks) <= 1
                and (pair not in left or not excluded(pair))):
            yield "two centres"

    if h == 3 and seq == [4, 3, 3, 3, 3, 2]:
        pair = tuple(v for v in points if degrees[v] != 3)
        if not excluded(pair):
            yield "centre and isolate"

    if h == 3 and d == 3 and seq[3] == 2:
        side = sum(1 << v for v in points if degrees[v] > 2)
        if side.bit_count() == 2 or all((a & side) not in (0, side) for a in blocks):
            yield "small support"

    if h > 4:
        return
    for q in combinations(points, 4):
        if len({lookup[e] for e in combinations(q, 2)}) != 3:
            continue
        pair = tuple(v for v in points if v not in q)
        b = sum(not crosses(a, pair) for a in blocks)
        assert b <= 3
        if 2 * (d - 3) < (4 - b) * (3, 2, 2, 1, 1)[h]:
            yield "four-set"
            return


def census(colours, root, table):
    cuts(colours)
    original = dict(zip(EDGES, colours, strict=True))
    swap = {root: 0, 0: root}
    lookup = {(u, v): original[tuple(sorted((swap.get(u, u), swap.get(v, v))))]
              for u, v in EDGES}
    count = Counter()
    full = Counter()
    for points in combinations(POINTS, 6):
        masks = Counter()
        for e in combinations((0, *points), 2):
            masks[lookup[e]] |= (1 << e[0]) | (1 << e[1])
        if any(m.bit_count() > 4 for m in masks.values()):
            continue
        count["valid"] += 1
        ds = {c: m for c, m in masks.items() if m.bit_count() == 4}
        h = sum(m & 1 for m in ds.values())
        if len(masks) == 15:
            full[h] += 1
            if h <= 2 and cut_test(points, ds, lookup, table):
                count["old"] += 1
        s = sum(1 << v for v in points)
        blocks = {min(m ^ 1, s ^ (m ^ 1)) for m in ds.values() if m & 1}
        tests = set(new_tests(points, ds, lookup, blocks))
        if not tests:
            continue
        # Independently score using the actual pairs, allowing either orientation.
        best = min(sum((a & m).bit_count() == 2 for m in ds.values() if not m & 1)
                   for t in combinations(points, 3)
                   if min(a := sum(1 << v for v in t), s ^ a) not in blocks)
        assert h <= 4 and best <= (2, 1, 1, 0, 0)[h]
        if h == 4:
            assert len(masks) < 15
        count.update(tests)
        count["any"] += 1
        count["missing"] += len(masks) < 15
    return count, full


def main():
    expected = {
        ("binary", 0): (1960, 1960, 0, 1680),
        ("cyclic", 0): (2010, 270, 0, 150),
        ("cyclic", 1): (2050, 262, 0, 32),
        ("Sharp40", 0): (2118, 580, 1, 50),
    }
    sharp = []
    table = cut_table()
    for name, colours in examples():
        for z in range({"binary": 1, "cyclic": 2, "Sharp40": 16}[name]):
            count, full = census(colours, z, table)
            row = count["valid"], sum(full.values()), count["old"], count["any"]
            print(name, z, row, "full by h", dict(sorted(full.items())))
            if (name, z) in expected:
                assert row == expected[name, z]
            if name == "binary":
                assert full == {3: 1680, 6: 280}
            if name == "cyclic":
                if not z:
                    assert full == {2: 150, 3: 120}
                assert count["two centres"] == (150, 12)[z]
                assert count["centre and isolate"] == (0, 20)[z]
            if name == "Sharp40":
                sharp.append(count["any"])
                if not z:
                    assert count["missing"] == 5
    assert (min(sharp), max(sharp)) == (50, 85)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable certificate checks.")
    main()
