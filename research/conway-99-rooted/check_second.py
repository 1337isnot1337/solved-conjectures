"""Enumerate signed 23-site induced graphs passing the local tests in SECOND.md."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations


P = range(6)
PAIRS = tuple(combinations(P, 2))
TRIPLES = tuple(combinations(P, 3))


def relabel(label, perm):
    return tuple(sorted(perm[i] for i in label))


def relabel_edges(edges, perm):
    return tuple(sorted(tuple(sorted(relabel(t, perm) for t in edge)) for edge in edges))


def residual_pairs(capacity, degree, i=0):
    """Multisets of unused positive pairs with prescribed degrees and upper bounds."""
    if i == len(PAIRS):
        if not any(degree):
            yield ()
        return
    a, b = PAIRS[i]
    for copies in range(min(capacity[i], degree[a], degree[b]) + 1):
        remaining = degree.copy()
        remaining[a] -= copies
        remaining[b] -= copies
        if i + 1 == len(PAIRS) or PAIRS[i + 1][0] != a:
            if remaining[a] != 0:
                continue
        for tail in residual_pairs(capacity, remaining, i + 1):
            yield (PAIRS[i],) * copies + tail


def core(e, labels):
    adj = [set() for _ in range(23)]

    def join(i, j):
        adj[i].add(j)
        adj[j].add(i)

    if e:
        join(0, 1)
    for i in range(6, 8 + 2 * e, 2):
        join(i, i + 1)
    for i, label in enumerate(labels, 6):
        for j in label:
            join(i, j)
    for i, row in enumerate(adj):
        signed_sum = sum(1 if j < 6 else -1 for j in row)
        assert signed_sum == (-6 if i < 6 else 2)
    return adj


def patterns(e):
    # The positive graph is empty or has its sole edge at 01.
    group = [p for p in permutations(P) if not e or set(p[:2]) == {0, 1}]
    pairs = [(a, b) for a, b in combinations(TRIPLES, 2) if len(set(a) & set(b)) <= 1]
    visited = set()
    for edges in combinations_with_replacement(pairs, 1 + e):
        if edges in visited:
            continue
        triples = [t for edge in edges for t in edge]
        if len(set(triples)) != len(triples):
            continue
        visited.update(relabel_edges(edges, p) for p in group)
        slots = [2 - e * (a == 0 and b == 1) - sum(a in t and b in t for t in triples)
                 for a, b in PAIRS]
        degree = [4 - 2 * e * (a < 2) - sum(a in t for t in triples) for a in P]
        if min(slots + degree) < 0:
            continue
        stabilizer = [p for p in group if relabel_edges(edges, p) == edges]
        capacity = slots.copy()
        if e:
            capacity[0] = 0  # The common neighbor of 0 and 1 is negative.
        seen = set()
        for zeros in residual_pairs(capacity, degree):
            if zeros in seen:
                continue
            seen.update(tuple(sorted(relabel(w, p) for w in zeros)) for p in stabilizer)
            assert len(zeros) == 9 - 5 * e
            labels = triples + [pair for pair, n in zip(PAIRS, slots)
                                for _ in range(n - zeros.count(pair))]
            assert len(labels) == 17
            adj = core(e, labels)
            if all(len(adj[i] & adj[j]) + (j in adj[i]) <= 2
                   for i, j in combinations(range(23), 2)):
                yield adj, zeros


def extensions(adj, zeros):
    """Simultaneously attach every zero site with two positive neighbors."""
    slots = {(i, j): 2 - (j in adj[i]) - len(adj[i] & adj[j])
             for i, j in combinations(range(23), 2)}

    def columns(pair):
        pool = [n for n in range(6, 23)
                if all(slots[p, n] for p in pair) and not adj[n].issuperset(pair)]
        for four in combinations(pool, 4):
            if any(not slots[key] for key in combinations(four, 2)):
                continue
            sites = set(pair + four)
            if all(len(sites & row) + (i in sites) <= 2 for i, row in enumerate(adj)):
                yield sites, tuple(combinations(pair + four, 2))

    options = {pair: list(columns(pair)) for pair in set(zeros)}
    order = sorted(zeros, key=lambda pair: len(options[pair]))
    chosen = []

    def feasible(depth):
        if depth == len(order):
            return True
        for sites, keys in options[order[depth]]:
            if any(slots[key] == 0 for key in keys):
                continue
            if any(len(sites & prev) > 2 for prev in chosen):
                continue
            chosen.append(sites)
            for key in keys:
                slots[key] -= 1
            if feasible(depth + 1):
                return True
            for key in keys:
                slots[key] += 1
            chosen.pop()
        return False

    return feasible(0)


if __name__ == "__main__":
    for e in (0, 1):
        counts, passing = Counter(), Counter()
        for adj, zeros in patterns(e):
            caps = sum(bool(adj[i] & adj[i + 1]) for i in range(6, 8 + 2 * e, 2))
            counts[caps] += 1
            if extensions(adj, zeros):
                passing[caps] += 1
        print("positive edges", e, "cores", [counts[i] for i in range(e + 2)],
              "passing", [passing[i] for i in range(e + 2)])
