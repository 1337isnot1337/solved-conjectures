"""Check the finite data in the Property S counterexample. Run with Python 3.12."""

from itertools import combinations_with_replacement, product
from math import comb, prod
from pathlib import Path


def table():
    text = Path(__file__).with_name("PROOF.md").read_text(encoding="utf-8")
    lines = [line.strip("|").split("|") for line in text.splitlines() if line.startswith("|")]
    rows = [[cell.strip() for cell in line] for line in lines]
    blocks = [row for row in rows if len(row) == 6 and row[1].isdigit()]
    assert len(blocks) == 2
    parameters = tuple(map(int, blocks[0][1:]))
    assert parameters == (74, 48, 57, 23, 39)
    assert list(map(int, blocks[1][1:])) == [2 * m - 1 for m in parameters]
    assert sum(2 * m - 1 for m in parameters) + 4 == 481
    data = [row for row in rows if len(row) == 9 and row[0].isdigit()]
    assert [int(row[0]) for row in data] == list(range(1, 11))
    return parameters, data


def check():
    m, data = table()
    # Each key is an anchor point. The value is one for a tail and zero for a head.
    pairs = [{i: 1, (i + 1) % 3: 0} for i in range(3)]
    triples = [pair | {3: 1} for pair in pairs]
    types = [(0, {}, triple) for triple in triples]
    sizes = {3}
    surplus = {1}
    for num, sign, *cells, size, tails in data:
        counts = {i: int(c) for i, c in enumerate(cells) if c != "–"}
        assert len(cells) == 5 and sign in {"0", "1"} and counts
        assert all(0 <= a <= m[i] for i, a in counts.items())
        for anchors in ([{3: 0}] if sign == "0" else pairs):
            total = len(anchors) + sum(m[i] for i in counts)
            marked = sum(anchors.values()) + sum(counts.values())
            assert (total, marked) == (int(size), int(tails))
            assert 2 * marked > total > marked
            sizes.add(total)
            surplus.add(2 * marked - total)
            types.append((int(num), counts, anchors))
    assert max(sizes) == 163 and max(sizes) ** 2 == 26569
    assert surplus == {1, 2}

    # Any two choices in a common block meet. With exactly one common
    # block and no common anchor, enumerate the possible common ranks.
    cross = set()
    for (j, left, a), (k, right, b) in combinations_with_replacement(types, 2):
        anchors = a.keys() & b.keys()
        blocks = left.keys() & right.keys()
        if len(anchors) + len(blocks) != 1:
            continue
        if anchors:
            x, = anchors
            assert not (a[x] and b[x])
        else:
            x, = blocks
            assert (3 in a) != (3 in b)
            low, high = (left[x], right[x]) if 3 in a else (right[x], left[x])
            assert low + high == m[x]
            assert set(range(1, 1 + low)).isdisjoint(range(m[x] - high + 1, m[x] + 1))
            cross.add((j, k, x))
    assert len(cross) == 15

    # Enumerate all five majority bits and all four individual extra points.
    for bits in product(range(2), repeat=9):
        assert any(len({bits[i] for i in blocks} | {bits[5 + x] for x in anchors}) == 1
                   for _, blocks, anchors in types)
    edges = sum(prod(comb(2 * m[i] - 1, m[i]) for i in blocks) for _, blocks, _ in types)
    print("481 vertices. All 512 color patterns and 15 singleton block pairs passed.")
    print(f"Edge sizes: {sorted(sizes)}. Strict tail surpluses: {sorted(surplus)}.")
    print(f"The expanded edge count has {len(str(edges))} decimal digits.")


if __name__ == "__main__":
    check()
