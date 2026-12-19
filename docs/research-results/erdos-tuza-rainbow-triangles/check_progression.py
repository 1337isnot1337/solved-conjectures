"""Check the five-point obstruction using only integer arithmetic."""
from functools import cache
from itertools import permutations, product
import json
from pathlib import Path


HUES = range(6)
PERMS = [p + tuple(i + 3 for i in p) for p in permutations(range(3))]
FAMILY = {"012", "013", "014", "023", "025", "045", "124", "125", "135", "234"}
ALLOWED = {
    t for t in product(HUES, repeat=3)
    if len(set(t)) < 3 or "".join(map(str, sorted(t))) in FAMILY
}
DATA = json.loads(Path(__file__).with_name("progression-weights.json").read_text())


@cache
def key(t):
    return min("".join(str(p[i]) for i in t) for p in PERMS)


def weight(name, t):
    return DATA[name].get(key(t), 0)


def score(y, u):
    a, b, c, d = y
    r, s, t, v, w = u
    return (
        DATA["uniform"][key(y)][r]
        + weight("pair", (a, r)) - weight("pair", (r, s))
        + weight("permutation", (a, r, s))
        + weight("cube", (c, r, v)) - weight("cube", (a, r, s))
        + weight("double", (a, b, r, s, t)) - weight("double", (b, d, r, t, w))
    )


def words(y, u=()):
    if len(u) == 5:
        yield u
        return
    for i in HUES:
        if all((i, j, k) in ALLOWED for j, k in zip(reversed(u), y)):
            yield from words(y, u + (i,))


def check(y):
    # Use both orientations and every word, including words with repeated colors.
    edges = [(u[:4], u[1:], score(y, u) + score(y, u[::-1])) for u in words(y)]
    potential = {p: 0 for p, _, _ in edges}
    potential.update({q: 0 for _, q, _ in edges})
    for _ in range(len(potential)):
        changed = False
        for p, q, cost in edges:
            if potential[q] > potential[p] + cost - 16:
                potential[q] = potential[p] + cost - 16
                changed = True
        if not changed:
            break
    low = min(cost + potential[p] - potential[q] for p, q, cost in edges)
    assert low >= 16, (y, low)
    return len(edges), low


def main():
    assert all(type(v) is int for name, tab in DATA.items() for x in tab.values()
               for v in (x if name == "uniform" else [x]))
    for t in product(HUES, repeat=3):
        assert sum(weight("permutation", q) for q in permutations(t)) == 0
    results = []
    for y in product(HUES, repeat=4):
        if "".join(map(str, y)) != key(y):
            continue
        a, b, c, d = y
        if (a, b, c) not in ALLOWED or (a, c, d) not in ALLOWED:
            continue
        row = DATA["uniform"][key(y)]
        assert len(row) == 6 and sum(row) == 0
        results.append(check(y))
    print("steps", len(results), "words", sum(n for n, _ in results),
          "minimum", min(v for _, v in results))


if __name__ == "__main__":
    main()
