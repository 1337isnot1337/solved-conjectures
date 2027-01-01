"""Compare every labelled split, without assuming positions of the bad singles."""

from itertools import combinations, product, permutations
from fractions import Fraction as F
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "subdivision"))
from masks import profile, sample, four

if not __debug__:
    raise RuntimeError("Enable assertions.")


def parity():
    """Compute both orbit tables directly from labelled triples."""
    points = set(range(9))
    family = set(range(5))
    all_triples = [set(t) for t in combinations(points, 3)]

    def hit(t):
        return len(t & family) % 2

    for a, expected, joint in [
        ({0, 5, 6}, [F(2, 5), F(23, 45), F(4, 9), 1], [0, F(1, 3), F(4, 15), F(3, 5)]),
        ({0, 1, 2}, [F(3, 5), F(7, 15), F(1, 3), 1], [0, F(4, 15), F(2, 15), F(2, 5)]),
    ]:
        for i in range(4):
            cs = [c for c in all_triples if len(c & a) == i]
            assert F(sum(map(hit, cs)), len(cs)) == expected[i]
            flags = [hit(c) * (1 - hit(set(t))) for c in cs for t in combinations(points - a - c, 3)]
            assert F(sum(flags), len(flags)) == joint[i]
    print("Parity tables agree")


parity()


def raw4(a, b):
    flags = list(a)
    pairs = list(combinations(flags, 2))
    for i, j in pairs:
        assert b[i, j] == b[tuple(k for k in flags if k not in (i, j))]
    singles = sum(a.values())
    doubles = sum(b.values()) // 2
    out = [
        1,
        singles,
        doubles,
        sum(a[i] * a[j] for i, j in permutations(flags, 2)),
        sum(b[i, j] * b[k, l] for i, j in pairs for k, l in pairs if len({i, j, k, l}) == 3) // 4,
        sum((a[i] + a[j]) * b[i, j] for i, j in pairs),
    ] + [0] * 9
    for i in flags:
        if a[i]:
            continue
        arms = {}
        for j in flags:
            if j == i:
                continue
            x, y = a[j], b[tuple(sorted((i, j)))]
            arms[j] = (x, y, max(x, y))
            out[6] += x * y
        cnt = sum(t[2] for t in arms.values())
        if cnt == 0:
            out[7] += 1
        if cnt == 2:
            out[8] += 1
        for j, k in permutations(arms, 2):
            pos = 9
            for h in range(3):
                for s in range(h, 3):
                    out[pos] += arms[j][h] * arms[k][s]
                    pos += 1
    return tuple(out)


def raw5(a, b):
    out = [1, sum(a.values()), sum(b.values()), sum(a[i] * a[j] for i, j in permutations(a, 2))] + [
        0
    ] * 13
    for i, x in a.items():
        for pair, y in b.items():
            out[4 if i in pair else 5] += x * y
    for j, k in permutations(b, 2):
        out[6 if set(j) & set(k) else 7] += b[j] * b[k]
    kids = [0] * len(four)
    for i in a:
        if a[i]:
            continue
        c = {}
        sides = {}
        for j in a:
            if i == j:
                continue
            u, v = a[j], b[tuple(sorted((i, j)))]
            c[j] = max(u, v)
            sides[j] = u, v, c[j]
            out[8] += u * v
        d = {}
        for j in combinations(c, 2):
            k = tuple(l for l in c if l not in j)
            d[j] = max(b[j], b[k])
        kids[four.index(raw4(c, d))] += 1
        for j, k in permutations(c, 2):
            pos = 9
            for s in range(3):
                for h in range(s, 3):
                    out[pos] += sides[j][s] * sides[k][h]
                    pos += 1
        for j in c:
            for pair, y in d.items():
                if j in pair:
                    out[15] += sides[j][0] * y
                    out[16] += sides[j][1] * y
    return tuple(out + kids)


exp4 = set()
for mask in range(128):
    a = {i: mask >> i & 1 for i in range(4)}
    b = {ij: mask >> (3 + (ij[0] ^ ij[1])) & 1 for ij in combinations(a, 2)}
    v = raw4(a, b)
    exp4.add(v)
    if all(a[i] == int(i < sum(a.values())) for i in a):
        assert v == profile(sum(a.values()), tuple(b[0, j] for j in range(1, 4)))
assert sorted(exp4) == four
print(128, len(exp4), "four masks")
exp5 = set()
ent = list(combinations(range(5), 2))
for mask in range(32768):
    a = {i: mask >> i & 1 for i in range(5)}
    b = {ij: mask >> (j + 5) & 1 for j, ij in enumerate(ent)}
    v = raw5(a, b)
    exp5.add(v)
    if all(a[i] == int(i < sum(a.values())) for i in a):
        assert v == sample(sum(a.values()), tuple(b.values()))
assert exp5 == {sample(f, b) for f in range(6) for b in product((0, 1), repeat=10)}
print(32768, len(exp5), "five masks")
