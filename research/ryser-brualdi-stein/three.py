"""Smallest periodic pivot support losing exactly three column labels."""

from collections import Counter


def run():
    # Central column 0 and symbols 0,1. Each branch has four columns,
    # three symbols and four rows (spoke and triangle).
    entry = {}
    matching = {}
    for i in range(3):
        u, p, q = range(2 + 3*i, 5 + 3*i)
        a, b, x, y = range(1 + 4*i, 5 + 4*i)
        f, g, k, h = range(4*i, 4*i + 4)
        entry[f] = {0: u, a: 0, b: 1}
        entry[g] = {x: u, a: p}
        entry[k] = {y: p, x: q}
        entry[h] = {y: u, b: q}
        if i == 1:
            matching[1] = (f, b)
            matching.update({u: (h, y), p: (g, a), q: (k, x)})
        else:
            if i == 2:
                matching[0] = (f, a)
            matching.update({u: (g, x), p: (k, y), q: (h, b)})

    for row in entry.values():
        assert len(set(row.values())) == len(row)
    for c in range(13):
        column = [row[c] for row in entry.values() if c in row]
        assert len(set(column)) == len(column)
    r, a, b = 0, 0, 1
    pairs = set()
    seen = set()
    probes = Counter()
    while True:
        state = (r, a, b, tuple(sorted(matching.items())))
        if state in seen:
            assert state == start
            break
        if not seen:
            start = state
        seen.add(state)
        assert len(seen) <= 30
        assert set(matching) == set(range(11))
        assert {r} | {i for i, j in matching.values()} == set(range(12))
        assert {a, b} | {j for i, j in matching.values()} == set(range(13))
        assert all(entry[i][j] == s for s, (i, j) in matching.items())
        s = entry[r][a]
        probes[r, a] += 1
        pairs.add((s, b))
        old_r, old_c = matching[s]
        matching[s] = r, a
        r, a, b = old_r, b, old_c
    assert len(seen) == 30 and len(probes) == sum(map(len, entry.values()))
    components = []
    while pairs:
        s, c = pairs.pop()
        S, C = {s}, {c}
        while incident := {(t, d) for t, d in pairs if t in S or d in C}:
            S.update(t for t, _ in incident)
            C.update(d for _, d in incident)
            pairs -= incident
        components.append((len(S), len(C)))
    assert sorted(components) == [(1, 1)] * 6 + [(1, 2)] * 3 + [(2, 1)]
    print("period 30, 11 symbols, 12 rows, 13 columns, 10 components")


if __name__ == "__main__":
    run()
