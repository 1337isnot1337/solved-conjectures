#!/usr/bin/env python3
"""Four independent representatives, the final case of OCTADS.md."""

from collections import Counter
from itertools import combinations, permutations, product


GROUPS = tuple(tuple(range(4*i, 4*i+4)) for i in range(4))
CROSS = tuple((a, b) for a, b in combinations(range(16), 2) if a//4 != b//4)


def covers():
    """Match group 0 in order to the other three. No further quotient."""
    for maps in product(permutations(range(4)), repeat=3):
        adj = [set() for _ in range(16)]
        for (i, j), perm in zip(combinations(range(4), 2), (range(4),)*3 + maps):
            for a, b in enumerate(perm):
                v, w = 4*i+a, 4*j+b
                adj[v].add(w)
                adj[w].add(v)
        yield adj


def indices(bits):
    while bits:
        low = bits & -bits
        yield low.bit_length()-1
        bits ^= low


def systems(adj, need):
    """Cover every cross pair exactly its remaining number of times."""
    rows, uses = [], {pair: 0 for pair in CROSS}
    for row in product(*GROUPS):
        if any(need[p] == 0 for p in combinations(row, 2)):
            continue
        if any(len(adj[a].intersection(row)) > 1 for a in row):
            continue
        for pair in combinations(row, 2):
            uses[pair] |= 1 << len(rows)
        rows.append(set(row))
    excluded = [sum(1 << j for j, r in enumerate(rows) if len(s & r) >= 3)
                for s in rows]

    def extend(active, chosen):
        if len(chosen) == 20:
            yield chosen
            return
        # Every completion selects a row for the pivot pair. Branch on
        # its first selected row and remove earlier options.
        pivot = None
        for pair, n in need.items():
            if not n:
                continue
            candidates = uses[pair] & active
            if candidates.bit_count() < n:
                return
            if pivot is None or candidates.bit_count() < pivot.bit_count():
                pivot = candidates
        for j in indices(pivot):
            active ^= 1 << j
            available = active & ~excluded[j]
            pairs = list(combinations(sorted(rows[j]), 2))
            for pair in pairs:
                need[pair] -= 1
                if not need[pair]:
                    available &= ~uses[pair]
            yield from extend(available, chosen+[rows[j]])
            for pair in pairs:
                need[pair] += 1

    yield from extend((1 << len(rows))-1, [])


def choices(adj, rows):
    """Possible pairs of neighbors among the 20 exterior singles."""
    pairs = []
    target = []
    for i, row in enumerate(rows):
        d = tuple(2-(a in row)-len(adj[a] & row) for a in range(16))
        target.append(d)
        others = [j for j, s in enumerate(rows) if len(s & row) <= 1]
        pairs.append({(j, k) for j, k in combinations(others, 2)
                      if len(rows[j] & rows[k]) <= 1 and
                      all(0 <= t-(a in rows[j])-(a in rows[k]) <= 1
                          for a, t in enumerate(d))})
    while True:
        before = sum(map(len, pairs))
        for i, options in enumerate(pairs):
            pairs[i] = {p for p in options if all(
                any(i in q for q in pairs[j]) for j in p)}
        if sum(map(len, pairs)) == before:
            return pairs, target


def cycle_selections(pairs):
    """All nonempty options here are unique. Thus take whole components."""
    if any(len(p) > 1 for p in pairs):
        raise AssertionError("more than one pair after reciprocity")
    remaining = {i for i, p in enumerate(pairs) if p}
    cycles = []
    while remaining:
        stack = [next(iter(remaining))]
        cycle = set()
        while stack:
            i = stack.pop()
            if i in remaining:
                remaining.remove(i)
                cycle.add(i)
                stack.extend(next(iter(pairs[i])))
        cycles.append(cycle)
    for mask in product((0, 1), repeat=len(cycles)):
        selected = set().union(*(s for t, s in zip(mask, cycles) if t))
        if len(selected) == 12:
            yield selected


def enough_contacts(rows, pairs, target, selected):
    """Each pair in group 0 needs at least four contacts in the 20 rows."""
    labels = list(combinations(GROUPS[0], 2))
    counts = Counter()
    for i, d in enumerate(target):
        if i in selected:
            j, k = next(iter(pairs[i]))
            used = tuple(a for a in GROUPS[0] if d[a]-(a in rows[j])-(a in rows[k]))
            if len(used) != 2:
                return False
            counts[used] += 1
        else:
            # Two distinct labels. Give each possible label full credit.
            possible = set()
            for u, v in combinations(labels, 2):
                if all((a in u)+(a in v) == d[a] for a in GROUPS[0]):
                    possible.update((u, v))
            if not possible:
                return False
            counts.update(possible)
    return all(counts[p] >= 4 for p in labels)


def main():
    totals = Counter()
    for adj in covers():
        totals["covers"] += 1
        need = {(a, b): 2-(a in adj[b])-len(adj[a] & adj[b]) for a, b in CROSS}
        if min(need.values()) < 0:
            continue
        totals["nonnegative demands"] += 1
        for rows in systems(adj, need):
            totals["tuple systems"] += 1
            pairs, target = choices(adj, rows)
            for selected in cycle_selections(pairs):
                totals["cycle selections"] += 1
                if enough_contacts(rows, pairs, target, selected):
                    raise AssertionError("survivor")
    print(dict(totals))
    print("No assignment meets the pair quotas.")


if __name__ == "__main__":
    main()
