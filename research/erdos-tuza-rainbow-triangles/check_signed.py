"""Check the normal Cayley obstruction with just Python's standard library."""
from itertools import combinations_with_replacement, permutations, product
import json
from operator import itemgetter
from pathlib import Path


HUES = range(6)
PERMS = [p + tuple(i + 3 for i in p) for p in permutations(range(3))]
FAMILY = {"012", "013", "014", "023", "025", "045", "124", "125", "135", "234"}
ALLOWED = {
    t for t in product(HUES, repeat=3)
    if len(set(t)) < 3 or "".join(map(str, sorted(t))) in FAMILY
}
SLOTS = ((0, 1), (1, 2), (0, 2))


def renumber(t):
    return min(tuple(p[i] for i in t) for p in PERMS)


def unordered(t):
    return min(renumber(q) for q in permutations(t))


def frames():
    """Permute x,y,z, and interchange the two entries in any even set of pairs."""
    for p in permutations(range(3)):
        for u, v in product(range(2), repeat=2):
            f = list(p)
            for (i, j), bit in zip(SLOTS, (u, v, u ^ v)):
                k = SLOTS.index(tuple(sorted((p[i], p[j]))))
                f.extend((3 + 2*k + bit, 4 + 2*k - bit))
            yield tuple(f)


def weights():
    data = json.loads(Path(__file__).with_name("signed-weights.json").read_text())
    assert set(data["balanced"]) == {
        "01342", "01345", "3580", "3584", "012", "035", "037", "056",
        "345", "356", "357",
    }
    lookup = []
    for key, coefficients in data["balanced"].items():
        table = {}
        for t in product(HUES, repeat=len(key)):
            c = coefficients.get("".join(map(str, renumber(t))), 0)
            assert type(c) is int
            table[t] = c
        for prefix in product(HUES, repeat=len(key)-1):
            assert sum(table[prefix + (h,)] for h in HUES) == 0
        lookup.append((itemgetter(*map(int, key)), table))
    triangle = {}
    for t in product(HUES, repeat=3):
        c = data["triangles"].get("".join(map(str, unordered(t))), 0)
        assert type(c) is int
        triangle[t] = c
    lookup.append((itemgetter(0, 1, 3), triangle))
    lookup.append((itemgetter(3, 5, 8), {k: -v for k, v in triangle.items()}))
    return lookup


def patterns():
    """Sort the first two pairs by switching, then try both orders of the last."""
    choices = {
        (a, b): [c for c in HUES if (a, b, c) in ALLOWED]
        for a, b in product(HUES, repeat=2)
    }
    for t in product(HUES, repeat=3):
        if t != unordered(t):
            continue
        ab, bc, ac = [choices[t[i], t[j]] for i, j in SLOTS]
        for (p, q), (r, s), (u, v) in product(
            combinations_with_replacement(ab, 2),
            combinations_with_replacement(bc, 2),
            product(ac, repeat=2),
        ):
            if all(h in ALLOWED for h in ((p, r, v), (p, s, u), (q, r, u), (q, s, v))):
                yield t + (p, q, r, s, u, v)


def main():
    if not __debug__:
        raise RuntimeError("Use ordinary Python with assertions enabled")
    lookup = weights()
    transforms = [itemgetter(*f) for f in frames()]
    assert len(transforms) == 24
    count, lower, upper = 0, None, None
    for t in patterns():
        score = 0
        for move in transforms:
            word = move(t)
            score += sum(table[indices(word)] for indices, table in lookup)
        assert score > 0, (t, score)
        count += 1
        lower = score if lower is None else min(lower, score)
        upper = score if upper is None else max(upper, score)
    print("patterns", count, "minimum", lower, "maximum", upper)


if __name__ == "__main__":
    main()
