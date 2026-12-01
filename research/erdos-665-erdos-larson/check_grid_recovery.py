"""Verify recovery using only the surviving incidence data of affine grids."""

from collections import defaultdict
from itertools import combinations, product


def recover(q, holes, traces, k, length_threshold):
    missing_rows = [set(range(q)) - {x for x, y in trace} for trace in traces]
    missing_cols = [set(range(q)) - {y for x, y in trace} for trace in traces]
    restored = [set(trace) for trace in traces]
    rejected = 0
    for x, y in holes:
        candidates = [i for i in range(len(traces))
                      if x in missing_rows[i] and y in missing_cols[i]]
        degrees = dict.fromkeys(candidates, 0)
        for i, j in combinations(candidates, 2):
            if not traces[i].isdisjoint(traces[j]):
                degrees[i] += 1
                degrees[j] += 1
        for i, degree in degrees.items():
            if len(traces[i]) <= length_threshold:
                continue
            if degree <= (k - 1)**2:
                restored[i].add((x, y))
            else:
                rejected += 1
    lines = {frozenset(word) for word in restored if len(word) == q}
    through = defaultdict(list)
    for line in lines:
        for cell in line:
            through[cell].append(line)
    remaining = set()
    for x, y in product(range(q), repeat=2):
        if len(through[x, y]) == q-2:
            partners = {(u, v) for u, v in product(range(q), repeat=2)
                        if u != x and v != y}
            for line in through[x, y]:
                partners.difference_update(line)
            assert len(partners) == q-1
            remaining.add(frozenset(partners | {(x, y)}))
    return lines | remaining, rejected, len(remaining)


def affine_words(q):
    return {frozenset((x, (a*x + b) % q) for x in range(q))
            for a in range(1, q) for b in range(q)}


def test(q, holes, wild):
    words = affine_words(q)
    traces = [word - holes for word in words if len(word - holes) >= 2]
    k = max(max(sum(x == i for x, y in holes) for i in range(q)),
            max(sum(y == j for x, y in holes) for j in range(q)))
    if wild:
        assert q > 4*(k+1)**2
        threshold = k*k + 1
    else:
        k = max(k, q-min(map(len, traces)))
        assert q-k > (k-1)**2
        threshold = 0
    restored, rejected, missing = recover(q, holes, traces, k, threshold)
    assert restored == words
    return len(words), len(holes), rejected, missing


if __name__ == "__main__":
    totals = [0, 0, 0, 0]
    for q in (17, 19, 23, 29, 31, 37, 41, 43):
        for shifts in ((0,), (0, 1), (0, 3)):
            holes = {(x, (x*x + t) % q) for x in range(q) for t in shifts}
            totals = [a+b for a, b in zip(totals, test(q, holes, False))]
    print(f"24 bounded grids: {totals[0]} words, {totals[1]} erased cells, "
          f"{totals[2]} false candidates.")
    totals = [0, 0, 0, 0]
    for q in (37, 41, 43, 47):
        for slopes in ((1, 1), (1, 2)):
            holes = {(x, slopes[0]*x % q) for x in range(q)}
            holes.update((x, (slopes[1]*x + 1) % q) for x in range(1, q))
            totals = [a+b for a, b in zip(totals, test(q, holes, True))]
    print(f"8 further grids: {totals[0]} words, {totals[2]} false candidates, "
          f"{totals[3]} unreported lines reconstructed from uncovered pairs.")
