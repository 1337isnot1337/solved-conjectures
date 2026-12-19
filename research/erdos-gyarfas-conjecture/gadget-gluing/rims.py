"""Physical path checks for RIMS.md. Use Python 3.12+."""
from collections import Counter
from itertools import product
from random import Random


def tree_path(a, b):
    # Equal-depth vertices in the binary heap rooted at 1.
    k = (a ^ b).bit_length()
    return [a >> i for i in range(k + 1)] + [b >> i for i in reversed(range(k))]


def closes(path, height):
    # Test simplicity on the actual vertices, including both tree paths.
    loop = path + tree_path(path[-1], path[0])[1:-1]
    n = len(loop)
    return 4 <= n <= 8 * height and not n & (n - 1) and len(set(loop)) == n


def alternate(c, height):
    # Try both starts on either side of y_i and all forward arc lengths.
    n = len(c)
    c = c + c
    for j in range(0, n, 2):
        chord = tree_path(c[j + 1], c[j + 3])
        for start in (c[j], c[j + 2]):
            for end in range(j + 4, j + n, 2):
                if closes([start] + chord + c[j + 4:end + 1], height):
                    return True
    return False


def shortcut(c, chord, gap, height, h):
    """Try a direct circuit, then extend from each end of an off-rim path."""
    n = len(c)
    assert c[0] == chord[0] and c[gap] == chord[-1] and 0 < gap <= n // 2
    direct = chord + c[1:gap][::-1]
    if not len(direct) & (len(direct) - 1) and len(direct) >= 4:
        assert len(set(direct)) == len(direct) <= 8 * height
        return True
    p = 1 << h.bit_length()
    for span in (2 * (p - h), 2 * (2 * p - h)):
        spare = span - len(chord) + 1
        for left in range(1, spare + 1):
            right = spare - left
            for sign in (-1, 1):
                before = [c[sign * j] for j in range(left, 0, -1)]
                after = c[gap + 1:gap + right + 1]
                if len(after) == right and closes(before + chord + after, height):
                    return True
    return False


def cases(h, n, q):
    rng = Random(h)
    height = h + 1  # Leave a branch for exterior contacts.
    base = 1 << height
    size = 1 << (h - 1)
    labels = Counter()
    for word in product(range(2), repeat=q):
        d = 2 * ((1 << h.bit_length()) - h)
        r = 1 if d == 4 else 3
        if word[-r] == word[r]:
            continue
        # Vertex x has index zero. Reserve its sibling y and two spare leaves.
        x = base + size * word[0]
        y = x + 1
        pools = [list(range(base + size * i + 2, base + size * (i + 1))) for i in (0, 1)]
        for pool in pools:
            rng.shuffle(pool)
        c = [x] + [pools[word[i % q]].pop() for i in range(1, n)]
        for gap in range(1, n // 2 + 1):
            if word[gap % q] == word[0]:
                a = c.copy()
                a[gap] = y
                assert shortcut(a, tree_path(x, y), gap, height, h)
                labels["sibling on cycle"] += 1
            # A sibling off C adjacent to x and to the vertex at gap.
            # At gap three we must also allow the shorter path via y alone.
            chord = [x, y, c[gap]] if gap == 3 else tree_path(x, y) + [c[gap]]
            assert shortcut(c, chord, gap, height, h)
            labels["sibling to rim"] += 1
        # If both contacts are at gap three they give an eight-cycle.
        assert len(set([y] + c[-3:] + c[:4])) == 8
        labels["two gaps of three"] += 1
        for z in (pools[0][0], pools[1][0], base + 2 * size):
            chord = [z, y, x >> 1, x]
            assert any(closes(chord + a[:j], height)
                       for a in (c[1:], c[:0:-1]) for j in range(1, n))
            labels["off rim, exterior" if z >= base + 2 * size else "off rim, inside"] += 1
    for _ in range(20):
        halves = [rng.sample(range(base + size * i, base + size * (i + 1)), n // 2)
                  for i in (0, 1)]
        c = [x for pair in zip(*halves) for x in pair]
        assert alternate(c, height)
        labels["alternating"] += 1
    print("h, L, period", h, n, q, dict(labels))


if __name__ == "__main__":
    for params in [(14, 92, 4), (8, 72, 8), (12, 88, 8)]:
        cases(*params)
