"""Exact leaf hierarchies, native carving widths, and local forest assignments."""
from functools import lru_cache
from itertools import combinations_with_replacement, permutations


def cuts(edges, n):
    return [sum(((shore >> x) ^ (shore >> y)) & 1 for x, y in edges)
            for shore in range(1 << n)]


def scores_and_minimal_shores(edges, owners):
    n = len(edges) + 1
    site_full = (1 << n) - 1
    internal = cuts(edges, n)
    assignments = [sum(((mask >> v) & 1) << i for i, v in enumerate(owners))
                   for mask in range(1 << n)]
    scores, shores = [], []
    for labels in range(1 << len(owners)):
        costs = [d + (word ^ labels).bit_count() for d, word in zip(internal, assignments)]
        best = min(costs)
        minimum = site_full
        for sites, cost in enumerate(costs):
            if cost == best:
                minimum &= sites
        assert costs[minimum] == best
        scores.append(best)
        shores.append(minimum)
    return scores, shores


def verify_uncrossing(shores):
    for s, x in enumerate(shores):
        for t, y in enumerate(shores):
            if s & t == s:
                assert x & y == x
            if s & t == 0:
                assert x & y == 0


def native_carving_width(edges, n):
    degrees = cuts(edges, n)
    table = [0] * (1 << n)
    for shore in range(1, 1 << n):
        if shore & (shore - 1) == 0:
            table[shore] = degrees[shore]
            continue
        minimum = len(edges)
        # Count each unordered bipartition once by fixing the smallest site.
        anchor = shore & -shore
        remainder = shore ^ anchor
        sub = remainder
        while sub:
            minimum = min(minimum, max(table[sub], table[shore ^ sub]))
            sub = (sub - 1) & remainder
        table[shore] = max(degrees[shore], minimum)
    return table[-1]


STAR = (((0, 1), (0, 2), (0, 3)), (1, 1, 2, 2, 3, 3))
PATH = (((0, 1), (1, 2), (2, 3)), (0, 0, 1, 2, 3, 3))


def canonical_splits(scores):
    full = len(scores) - 1
    return tuple(s for s in range(1, full) if s < (s ^ full) and scores[s] == 1)


def six_leaf_layouts():
    hierarchies = {}
    for edges, base_owners in (STAR, PATH):
        for owners in sorted(set(permutations(base_owners))):
            scores, _ = scores_and_minimal_shores(edges, owners)
            hierarchies[canonical_splits(scores)] = edges, owners, scores
    assert len(hierarchies) == 105
    cases = 0
    for edges, owners in (STAR, PATH):
        scores, minimal = scores_and_minimal_shores(edges, owners)
        verify_uncrossing(minimal)
        for other_edges, other_owners, other_scores in hierarchies.values():
            native = edges + tuple((4+x, 4+y) for x, y in other_edges)
            native += tuple((x, 4+y) for x, y in zip(owners, other_owners))
            width = native_carving_width(native, 8)
            optimum = min(max(scores[s] + other_scores[s] for s in splits)
                          for splits in hierarchies)
            assert optimum <= width <= (3 * optimum + 1) // 2 + 1
            cases += 1
    return cases


def hub_placements(degrees):
    for d in degrees:
        for x in range(d + 1):
            for y in range(d - x + 1):
                yield x, y, d-x-y


@lru_cache(None)
def injections(count):
    return tuple(permutations(range(3), count))


def local_assignments(degrees):
    cases = 0
    for rows in combinations_with_replacement(hub_placements(degrees), 3):
        ds = tuple(map(sum, rows))
        bound2 = max(2 * max(ds), sum(ds))
        spare = (3 * max(ds) + 1) // 2 - 1
        baseline = [sum(min(row[i], d - row[i]) for row, d in zip(rows, ds))
                    for i in range(3)]
        eligible = [h for h in range(3) if 2 * max(rows[h]) <= ds[h]]
        # A tied median can also sit at a different trinode.
        for mask in range(1 << len(eligible)):
            centered = [h for j, h in enumerate(eligible) if mask >> j & 1]
            for directions in injections(len(centered)):
                loads = baseline.copy()
                for h, i in zip(centered, directions):
                    loads[i] += ds[h] - 2 * rows[h][i]
                if 2 * max(loads) <= bound2 and min(loads) <= spare:
                    break
            else:
                raise AssertionError((rows, centered))
            cases += 1
    return cases


def petersen():
    edges = [(i, (i+1) % 5) for i in range(5)]
    edges += [(5+i, 5+(i+2) % 5) for i in range(5)] + [(i, 5+i) for i in range(5)]
    sides = ((0, 1, 2, 3, 5), (4, 6, 7, 8, 9))
    trees, owners = [[], []], [[], []]
    for x, y in edges:
        i, j = int(x in sides[1]), int(y in sides[1])
        if i == j:
            trees[i].append((sides[i].index(x), sides[i].index(y)))
        else:
            owners[i].append(sides[i].index(x))
            owners[j].append(sides[j].index(y))
    scores = [scores_and_minimal_shores(t, o)[0] for t, o in zip(trees, owners)]
    w = max(scores[0][s] + scores[1][s] for s in canonical_splits(scores[0]))
    assert w <= 4
    # Recover the entire native graph from the same paired socket order.
    restored = [tuple(sorted((sides[0][x], sides[1][y]))) for x, y in zip(*owners)]
    for side, tree in zip(sides, trees):
        restored += [tuple(sorted((side[x], side[y]))) for x, y in tree]
    assert sorted(restored) == sorted(tuple(sorted(e)) for e in edges)
    return w, native_carving_width(edges, 10)


if __name__ == "__main__":
    print("Labelled hierarchies on six leaves: 105; physical pairs checked:", six_leaf_layouts())
    print("Local median placements, degrees 2 through 5 or all 6:",
          local_assignments(range(2, 6)) + local_assignments([6]))
    print("Petersen input-tree score and exact native carving width:", petersen())
