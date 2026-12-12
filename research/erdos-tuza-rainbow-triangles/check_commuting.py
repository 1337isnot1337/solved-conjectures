"""Verify the five-vertex integer certificate for the commuting case."""
from itertools import combinations, permutations, product
from pathlib import Path

COLORS = range(6)
PALETTES = {"012", "013", "014", "023", "025", "045", "124", "125", "135", "234"}
HUES = [p + tuple(c + 3 for c in p) for p in permutations(range(3))]


def legal(a, b, c):
    return len({a, b, c}) < 3 or "".join(map(str, sorted([a, b, c]))) in PALETTES


def edge(i, j):
    a, b = sorted((i, j))
    return b * (b - 1) // 2 + a


def indices(p):
    return tuple(edge(p[i], p[j]) for j in range(len(p)) for i in range(j))


def code(word):
    value = 0
    for c in word:
        value = 6 * value + c
    return value


def representatives():
    reps = [()]
    for n in range(2, 6):
        seen = bytearray(6 ** (n * (n - 1) // 2))
        maps = [indices(p) for p in permutations(range(n))]
        new = []
        for root in reps:
            for star in product(COLORS, repeat=n-1):
                w = root + star
                if seen[code(w)] or not all(
                    legal(root[edge(i, j)], star[i], star[j])
                    for i, j in combinations(range(n-1), 2)
                ):
                    continue
                new.append(w)
                for h in HUES:
                    v = tuple(h[c] for c in w)
                    for perm in maps:
                        seen[code(v[i] for i in perm)] = 1
        reps = new
        print("vertices", n, "orbits", len(reps), "labeled", sum(seen))
    assert sum(seen) == 3329856
    return reps


def tables():
    # Mark the first vertex of the root, or its first two as an unordered pair.
    data = {}
    for line in Path(__file__).with_name("commuting-weights.txt").read_text().splitlines():
        key, wt = line.split()
        word = tuple(map(int, key))
        m = len(word) - 6
        assert m in (1, 2) and all(c in COLORS for c in word)
        for p in permutations(range(4)):
            if set(p[:m]) != set(range(m)):
                continue
            perm = indices(p) + tuple(6 + i for i in p[:m])
            for h in HUES:
                k = tuple(h[word[i]] for i in perm)
                assert data.setdefault(k, int(wt)) == int(wt)
    return data


def score(w, data):
    total = 0
    for v in range(5):
        root = sorted(set(range(5)) - {v})
        for m in (1, 2):
            for marked in combinations(root, m):
                p = marked + tuple(i for i in root if i not in marked)
                q = tuple(w[t] for t in indices(p))
                a = w[edge(marked[0], v)]
                if m == 1:
                    total += 6 * data.get(q + (a,), 0)
                    total -= sum(data.get(q + (c,), 0) for c in COLORS)
                else:
                    b = w[edge(marked[1], v)]
                    total += data.get(q + (a, b), 0) - data.get(q + (b, a), 0)
    return total


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    for h in HUES:
        for a, b, c in product(COLORS, repeat=3):
            assert legal(a, b, c) == legal(h[a], h[b], h[c])
    data = tables()
    reps = representatives()
    values = [score(w, data) for w in reps]
    for w, value in zip(reps, values):
        if value == 0:
            for i, j, k in combinations(range(5), 3):
                cs = {w[edge(i, j)], w[edge(i, k)], w[edge(j, k)]}
                assert not (len(cs) == 2 and max(cs) < 3)
    mono = score((0,) * 10, data)
    print("scores", min(values), max(values), min(t for t in values if t),
          values.count(0), mono, sum(values))
    assert len(values) == 6222 and min(values) >= 0 and mono == 433969920
    assert values.count(0) == 569 and min(t for t in values if t) == 36702576
