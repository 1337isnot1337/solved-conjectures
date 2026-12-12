"""Small finite checks of the face and order arguments in SEPARATORS.md."""
from itertools import combinations, permutations, product


def subsets(items):
    items = tuple(items)
    return [frozenset(s) for r in range(len(items) + 1)
            for s in combinations(items, r)]


def prune():
    # Every triple family on five points. Compare one-pair and parallel
    # deletion of positive pair degrees below two, and count ordered charges.
    vertices = range(5)
    pairs = [frozenset(p) for p in combinations(vertices, 2)]
    families = changed = survived = 0
    for start in subsets(frozenset(p) for p in combinations(vertices, 3)):
        results = []
        for parallel in [False, True]:
            family = start
            charged = set()
            while True:
                weak = [p for p in pairs if sum(p <= t for t in family) == 1]
                if not weak:
                    break
                pay = weak if parallel else weak[:1]
                assert charged.isdisjoint(pay)
                charged.update(pay)
                family = {t for t in family if not any(p <= t for p in pay)}
            assert 6 * (len(start) - len(family)) <= 3 * 2 * len(charged)
            results.append(family)
        assert results[0] == results[1]
        families += 1
        changed += family != start
        survived += bool(family)
    return families, changed, survived


def masks():
    # Realize the smallest possible complex satisfying the old invariant.
    # Each clique must be tested with its own retained set.
    W, x = set(range(3)), (3, 4, 5)
    witnesses = joins = 0
    for edges in subsets(combinations(x, 2)):
        cliques = [c for c in subsets(x) if all(p in edges for p in
                   combinations(sorted(c), 2))]
        for i in W:
            for masks in product(subsets(W - {i}), repeat=3):
                omit = dict(zip(x, masks))
                old = [c | W.difference(*(omit[v] for v in c)) for c in cliques]
                for earlier in subsets(range(i)):
                    dropped = earlier | {i}
                    for c in cliques:
                        kept = W.difference(dropped, *(omit[v] for v in c))
                        assert i not in c | kept
                        assert any(c | kept | {i} <= f for f in old)
                    witnesses += 1

    for B, C in product(subsets(W), repeat=2):
        for A, D in product(subsets(B), subsets(C)):
            old = {3, 4} | (W - A - D)
            link_root = {3, 4} | (W - B - C)
            assert link_root <= old
            full = link_root | {6, 7}
            for clique in subsets([3, 4, 6, 7]):
                if clique & {6, 7}:
                    assert clique | (W - (B | C)) <= full
            joins += 1
    return witnesses, joins


def count_backwards():
    # For two required trials in a 3-face, group witnesses by the one
    # exposed coordinate. Bounds must hold even with a choice of prefix.
    V = set(range(6))
    totals = positive = 0
    # Downward closures need not be clique complexes of graphs.
    for facets in [[{0, 1, 2}, {0, 1, 3}, {0, 4, 5}, {2, 3, 5}],
                   [{0, 1, 2, 3}, {1, 2, 3, 4}, {2, 3, 4, 5}],
                   [{0, 1, 2, 3, 4, 5}]]:
        W = [w for w in permutations(V, 3) if any(set(w) <= f for f in facets)]
        for S, x, omit, threshold in product(combinations(range(3), 2), V,
                                             subsets(range(3)), range(1, 5)):
            hits = {}
            outside, = set(range(3)) - set(S)
            for w in W:
                for i in S:
                    keep = set(range(3)) - {j for j in S if j <= i}
                    a = {w[j] for j in keep}
                    b = {w[j] for j in keep - omit}
                    empty = {v for v in V - a if any(a | {v} <= f for f in facets)}
                    one = {v for v in empty - {x} if x not in b and v not in b
                           and any(b | {v, x} <= f for f in facets)}
                    if not any(w[i] in A and len(A) <= threshold for A in [empty, one]):
                        break
                else:
                    u = w[outside]
                    hits[u] = hits.get(u, 0) + 1
            assert all(count <= threshold**2 for count in hits.values())
            totals += 1
            positive += bool(hits)
    return totals, positive


if __name__ == "__main__":
    print("families, changed, nonempty after pruning:", *prune())
    print("witness patterns, joins:", *masks())
    print("backwards counts, positive cases:", *count_backwards())
