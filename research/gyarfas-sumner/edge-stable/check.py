"""Finite checks for the rank proof, using only the standard library."""

from collections import Counter
from itertools import combinations


def graphs(n):
    pairs = list(combinations(range(n), 2))
    for code in range(1 << len(pairs)):
        adj = [0] * n
        for i, (u, v) in enumerate(pairs):
            if code >> i & 1:
                adj[u] |= 1 << v
                adj[v] |= 1 << u
        yield adj


def ranks(adj):
    rank = [-1]
    for a in range(1, 1 << len(adj)):
        splits = [a & row for row in adj if 0 < a & row < a]
        rank.append(1 + max((min(rank[s], rank[a ^ s]) for s in splits), default=-1))
    return rank


def covers(rank, r):
    # Exact minimum number of sets of rank < r covering each subset.
    cost = [0]
    for a in range(1, len(rank)):
        if rank[a] < r:
            cost.append(1)
            continue
        best = a.bit_count()
        s = (a - 1) & a
        while s:
            if rank[s] < r:
                best = min(best, 1 + cost[a ^ s])
            s = (s - 1) & a
        cost.append(best)
    return cost


def inspect(adj, stats):
    rank = ranks(adj)
    universe = len(rank) - 1
    stats["graphs"] += 1
    for r in range(1, rank[-1]+1):
        nu = covers(rank, r)
        pieces = [a for a in range(len(rank)) if rank[a] <= r]
        predictions = {}
        for y in pieces:
            if nu[y] <= 2:
                continue
            stats["pieces"] += 1
            p = 0
            for z, row in enumerate(adj):
                sides = (rank[y & row] < r, rank[y & ~row] < r)
                assert sum(sides) == 1
                if sides[1]:
                    p |= 1 << z
            predictions[y] = p
        # The local incidence step uses no ambient degree bound.
        for a in pieces:
            images = {p for y, p in predictions.items() if nu[y & a] > 2}
            assert len(images) <= 1
            stats["occupied"] += bool(images)
        for y, p in predictions.items():
            for z, q in predictions.items():
                if rank[y & q] == r:
                    assert nu[z & ~p] <= 2 ** r
                    stats["interactions"] += 1
                    stats["different predictions"] += (p != q)
                    stats["tight interaction bound"] += (nu[z & ~p] == 2 ** r)
        # A rank-r intersection by itself need not pin the prediction.
        for y, z in combinations(predictions, 2):
            if predictions[y] != predictions[z] and rank[y & z] == r:
                stats["rank alone insufficient"] += 1
        # Check arbitrary lists of local indices inside maximal cliques.
        for y, p in predictions.items():
            clique = [a for a in range(1, universe + 1)
                      if not (a & ~p) and
                      all((adj[i] | (1 << i)) & a == a
                          for i in range(len(adj)) if a >> i & 1)]
            for a in clique:
                if any(a != c and not (a & ~c) for c in clique):
                    continue
                u = a
                while u:
                    covered = 0
                    for i, row in enumerate(adj):
                        if u >> i & 1:
                            covered |= p & ~row
                    assert nu[covered & y] <= u.bit_count()
                    if u == a:
                        assert covered == p
                    stats["clique index sets"] += 1
                    u = (u - 1) & a


if __name__ == "__main__":
    stats = Counter()
    for n in range(1, 6):
        for adj in graphs(n):
            inspect(adj, stats)
    print(dict(sorted(stats.items())))
