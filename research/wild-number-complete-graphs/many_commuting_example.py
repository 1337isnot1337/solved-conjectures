"""An asymmetric ten-colour redraw for the five commuting colours test."""

from itertools import combinations

V = range(16)
colours = range(1, 16)
pairs = list(combinations(colours, 2))
fixed = {7, 11, 12, 14, 15}
mate = {c: [x ^ c for x in V] for c in fixed}
rows = """5381d0ce2a9f647b
8c6b542f0de319a7
921a7654b038efcd
68329d0a147ef5bc
10b9c7e5d3f2486a
47a60c31ef2d5b89
ab4e28fd5c019736
d9756342c1ba80fe
35f0e176ab89dc42
24071fb398c6aed5"""
for c, line in zip(sorted(set(colours) - fixed), rows.splitlines(), strict=True):
    mate[c] = [int(x, 16) for x in line]

for x in V:
    assert {mate[c][x] for c in colours} == set(V) - {x}
    assert all(mate[c][mate[c][x]] == x for c in colours)


def length(x, word):
    y = x
    for i in range(1, 17):
        for a in word:
            y = mate[a][y]
        if y == x:
            return i
    raise AssertionError("not a permutation")


def mixed(t):
    team = {0, *t}
    return sum(0 < sum(mate[c][x] in team for x in team) < 8 for c in colours)


orders = [[length(x, pair) for pair in pairs] for x in V]
squares = {pair for i, pair in enumerate(pairs) if all(s[i] == 2 for s in orders)}
assert squares == set(combinations(sorted(fixed), 2))
assert max(s.count(2) for s in orders) == 26
assert len({tuple(sorted(s)) for s in orders}) == 16
assert length(0, (1, 2, 4)) == 13
assert min(mixed(t) for t in combinations(colours, 7)) == 9
print("10 commuting pairs, 16 signatures, a 13-cycle and at least 9 mixed colours")
