from itertools import combinations
from collections import Counter


def longest(edges):
    best = ((), ())

    def visit(vs, es):
        nonlocal best
        if len(vs) > len(best[0]):
            best = vs, es
        for i, e in enumerate(edges):
            if vs[-1] in e and i not in es:
                for w in e.difference(vs):
                    visit(vs + (w,), es + (i,))

    for v in set.union(set(), *map(set, edges)):
        visit((v,), ())
    return best


def check(edges):
    vv, ee = longest(edges)
    if not ee:
        return None
    S = set(vv)
    partial = {i for i in ee if not edges[i] <= S}
    seen = {(vv, ee)}
    todo = list(seen)
    while todo:
        vs, es = todo.pop()
        assert {i for i in es if not edges[i] <= S} == partial
        for i, e in enumerate(edges):
            if vs[-1] not in e:
                continue
            if i in es:
                j = es.index(i)
                pivots = [j]
            else:
                assert e <= S
                pivots = [j for j, v in enumerate(vs[:-1]) if v in e]
            for j in pivots:
                new = (vs[: j + 1] + vs[:j:-1], es[:j] + (i,) + es[:j:-1])
                assert len(set(new[0])) == len(vs) and len(set(new[1])) == len(es)
                assert all(
                    new[0][t] in edges[h] and new[0][t + 1] in edges[h]
                    for t, h in enumerate(new[1])
                )
                if new not in seen:
                    seen.add(new)
                    todo.append(new)
    A = {vs[-1] for vs, es in seen}
    U = A | {
        v
        for j, v in enumerate(vv)
        if (j > 0 and vv[j - 1] in A) or (j + 1 < len(vv) and vv[j + 1] in A)
    }
    exceptional = {i for i, e in enumerate(edges) if e & A and not e <= U}
    rim = {i for j, i in enumerate(ee) if vv[j] in A or vv[j + 1] in A}
    assert exceptional <= rim and len(rim) <= 2 * len(A)
    return bool(partial), bool(exceptional), len(seen)


stats = Counter()
paths = 0
for n in (4, 5, 6):
    pool = list(map(frozenset, combinations(range(n), 3)))
    sizes = range(1, min(len(pool), 4 if n == 6 else 10) + 1)
    for k in sizes:
        for edges in combinations(pool, k):
            if n == 6 and any(len(x & y) > 1 for x, y in combinations(edges, 2)):
                continue
            partial, exceptional, count = check(edges)
            paths += count
            stats[partial, exceptional] += 1
print(dict(stats), paths)
