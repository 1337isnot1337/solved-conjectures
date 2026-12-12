#!/usr/bin/env python3
"""Cross-check the fixed labels, the short exceptions and four-direction rule."""
from itertools import combinations, combinations_with_replacement as multi, count, product

# Independent integer labels for a sample starting configuration. The three
# ordinary small values have many additive coincidences. The mark is isolated.
b = 12
old = [0, 1, 2, b]
fresh = (257**i for i in count(1))
p = [next(fresh) for _ in range(4)]
D = set(range(4))
R = sum(p)
N = 2*b + R
points = old + p
rows = []
for gen in (1, 2):
    for pair in combinations(range(4), 2):
        I = set(pair)
        J = D - I
        for k in range(4):
            length = 3 if k in I else 4
            total = N - sum(p[i] for i in pair) - (b if length == 3 else 0)
            slots = [next(fresh) for _ in range(length - 1)]
            slots.append(total - sum(slots))
            points.extend(slots)
            rows.append((gen, I, k, tuple(sorted(slots))))
assert len(set(points)) == len(points)

pairs = {}
for u, v in multi(points, 2):
    pairs.setdefault(u+v, set()).add(tuple(sorted((u, v))))
for ps in pairs.values():
    assert len({a.count(b) for a in ps}) == 1
for a in combinations(p, 2):
    assert pairs[sum(a)] == {a}
four = {tuple(sorted(a+c)) for u, ps in pairs.items()
        for a in ps for c in pairs.get(R-u, set())}
assert four == {tuple(p)}

# Check the fixed triple assertion directly, including repetitions.
short = {}
long = {}
for gen, I, k, row in rows:
    if len(row) == 3:
        short[row] = tuple(sorted(p[j] for j in D-I))
    else:
        long[row] = tuple(sorted(p[i] for i in I))
trials = hits = 0
for triple in multi(sorted(set(points)-{b}), 3):
    trials += 1
    ps = pairs.get(sum(triple)-b)
    if ps:
        assert ps == {short[triple]}
        hits += 1
assert hits == len(short)
for row, pair in long.items():
    assert pairs[N-sum(row)] == {pair}
for row in short:
    for other in short:
        assert (sum(row)+sum(other) == N) == (set(short[row]).isdisjoint(short[other]))

# Two layers. Test all ways in which four directions could change, using
# support only. Each varied short row forbids its all-zero variation.
directions = 0
for I0 in combinations(range(4), 2):
    I = set(I0)
    J = D-I
    for first, last in product(range(16), repeat=2):
        A, B = [{i for i in D if z & (1 << i)} for z in (first, last)]
        # If s in the first layer projects to the distinguished pair,
        # it is actually a pair only for variations confined to I.
        if A <= I and A:
            assert any(k in I for k in A)
            assert not A <= J
        # For a critical lift any long/short row that fits has a
        # variation outside the support of the only possible completion.
        legal_long = [k for k in J if k in B]
        legal_short = [k for k in I if k in B and B <= I]
        assert (not B) + bool(legal_long) + bool(legal_short) == 1
        if legal_long:
            assert not B <= I
        if legal_short:
            assert not B <= J
        directions += 1
print(len(points), "labels,", len(rows), "rows,", trials, "triples,", hits,
      "expected exceptions,", directions, "two-layer support choices")
