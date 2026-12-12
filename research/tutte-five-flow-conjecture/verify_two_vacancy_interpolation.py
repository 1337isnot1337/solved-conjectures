"""Check interpolation by cuts against enumeration in the native cycle space."""

from collections import Counter, defaultdict
from itertools import combinations, product

from verify_rooted_five_flow_signing_shores import odd_lift, rooted_lift
from verify_rooted_frontier_exchanges import reachable


def physical_rows(n, edges, root):
    adj = [set() for _ in range(n)]
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    links = [edge for edge in edges if root not in edge]
    states = defaultdict(list)
    for half in combinations(sorted(set(range(n)) - {root}), n // 2 - 1):
        plus = {root, *half}
        slots = [(2 if v in plus else 7) - 2 * (v in adj[root]) for v in range(n)]
        for vacancy in range(n):
            if vacancy == root:
                continue
            demand = [3 * (3 - (v in adj[root])) - 2 * (cap - (v == vacancy))
                      for v, cap in enumerate(slots)]
            demand[root] = 0
            values = odd_lift(n, links, demand)
            if values is None:
                continue
            owned = tuple((x + 3) // 2 for x in values)
            arcs = [dict() for _ in range(n)]
            for (a, b), t in zip(links, owned):
                arcs[a][b], arcs[b][a] = t, 3 - t
            W = reachable(arcs, vacancy)
            for i, (a, b) in enumerate(links):
                if vacancy in (a, b) and not {a, b} <= W:
                    states[i, vacancy].append(owned)
    return links, adj, states


def compare(links, A, B, mark, u, v):
    arcs = []
    for idx, ((a, b), t, other) in enumerate(zip(links, A, B)):
        if idx == mark:
            assert (t, other) == ((3, 0) if b == u else (0, 3))
            continue
        if t != other:
            tail, head = (a, b) if t > other else (b, a)
            arcs.append((tail, head, abs(t - other), idx))
    return [(v, u, 4, mark)] + arcs


def cycle_space(n, arcs):
    """Choose non-tree values; conservation then fixes each tree edge."""
    root = list(range(n))

    def component(x):
        while root[x] != x:
            x = root[x]
        return x

    # Put the marked edge in the forest before considering other native edges.
    forest = [dict() for _ in range(n)]
    chords = []
    for i, (a, b, bound, _) in enumerate(arcs):
        f, g = component(a), component(b)
        if f == g:
            chords.append(i)
        else:
            root[f] = g
            forest[a][b] = forest[b][a] = i
    order = []
    leaves = [v for v, row in enumerate(forest) if len(row) == 1]
    while leaves:
        v = leaves.pop()
        if not forest[v]:
            continue
        w, i = forest[v].popitem()
        del forest[w][v]
        order.append((v, w, i))
        if len(forest[w]) == 1:
            leaves.append(w)
    for choice in product(*(range(arcs[i][2] + 1) for i in chords)):
        load = [0] * len(arcs)
        div = [0] * n
        for q, i in zip(choice, chords):
            a, b = arcs[i][:2]
            load[i] = q
            div[a] += q
            div[b] -= q
        for v, w, i in order:
            q = (-div[v] if arcs[i][0] == v else div[v]) % 5
            if q > arcs[i][2]:
                break
            load[i] = q
            div[w] += div[v]
        else:
            yield tuple(load)


def cut_intervals(n, arcs):
    """Independent direct cut tests for every allowed sign subset and load."""
    v, u = arcs[0][:2]
    total = [0] * n
    for a, b, cap, _ in arcs:
        total[a] += cap
        total[b] -= cap
    assert set(total) <= {-5, 0, 5} and total[v] == 5 and total[u] == -5
    sources = [a for a, d in enumerate(total) if d == 5]
    sinks = [a for a, d in enumerate(total) if d == -5]
    used = sorted({a for arc in arcs for a in arc[:2]})
    cuts = []
    for mask in range(1, (1 << len(used)) - 1):
        X = {a for i, a in enumerate(used) if mask & (1 << i)}
        capacity = sum(c for a, b, c, _ in arcs[1:] if a in X and b not in X)
        cuts.append((X, capacity, (v in X) - (u in X)))
    profiles = set()
    for k in range(len(sources) + 1):
        for plus in combinations(sources, k):
            for minus in combinations(sinks, k):
                change = tuple(5 * ((a in plus) - (a in minus)) for a in range(n))
                low, high = 0, 4
                for X, cap, separates in cuts:
                    excess = sum(change[a] for a in X) - cap
                    if separates == 1:
                        low = max(low, excess)
                    elif separates == -1:
                        high = min(high, -excess)
                    elif excess > 0:
                        break
                else:
                    profiles.update((change, q) for q in range(low, high + 1))
    return profiles


def inspect(n, edges, root, limit=45):
    links, adj, states = physical_rows(n, edges, root)
    masks = [sum(1 << v for v in row) for row in adj]
    counts = Counter()
    for mark, (u, v) in enumerate(links):
        for A, B in product(states[mark, u], states[mark, v]):
            arcs = compare(links, A, B, mark, u, v)
            profiles = set()
            two = [dict() for _ in range(n)]
            for a, b, cap, i in arcs[1:]:
                if cap >= 2:
                    two[a][b] = 1
                if cap >= 3:
                    two[b][a] = 1
            bypass = v in reachable(two, u) or u in reachable(two, v)
            succeeded = False
            obstructed = True
            for load in cycle_space(n, arcs):
                q = load[0]
                div = [0] * n
                for (a, b, _, _), t in zip(arcs, load):
                    div[a] += t
                    div[b] -= t
                profiles.add((tuple(div), q))
                if any(load) and any(t != arc[2] for t, arc in zip(load, arcs)):
                    obstructed = False
                if not (1 <= q <= 3):
                    continue
                shifted = list(A)
                for (a, b, _, i), t in zip(arcs, load):
                    shifted[i] += -t if links[i] == (a, b) else t
                assert all(0 <= t <= 3 for t in shifted)
                occupied = [0] * n
                for (a, b), t in zip(links, shifted):
                    occupied[a] += 3 - t
                    occupied[b] += t
                signs = [1] * n
                for a in set(range(n)) - {root}:
                    native = occupied[a] + (a == u) + 2 * (a in adj[root])
                    assert native in (2, 7)
                    signs[a] = 1 if native == 2 else -1
                assert not sum(signs)
                assert rooted_lift(n, edges, masks, signs, root, edges.index(links[mark]))
                succeeded = True
            assert profiles == cut_intervals(n, arcs)
            assert not bypass or succeeded
            counts['pairs'] += 1
            counts['repairs'] += succeeded
            counts['repairs without two-copy bypass'] += succeeded and not bypass
            counts['only zero and full'] += obstructed
            if counts['pairs'] >= limit:
                return counts
    return counts


if __name__ == '__main__':
    petersen = ([(i, (i + 1) % 5) for i in range(5)] +
                [(5 + i, 5 + (i + 2) % 5) for i in range(5)] +
                [(i, 5 + i) for i in range(5)])
    total = Counter()
    second = [(0, 1), (0, 3), (0, 4), (1, 4), (1, 8), (2, 4), (2, 7),
              (2, 8), (3, 6), (3, 9), (5, 7), (5, 8), (5, 9), (6, 7), (6, 9)]
    for name, graph in [('Petersen', petersen), ('two triangles', second)]:
        result = inspect(10, graph, 0, limit=10000)
        total.update(result)
        print(name, dict(result))
    assert total['repairs without two-copy bypass'] and total['only zero and full']
