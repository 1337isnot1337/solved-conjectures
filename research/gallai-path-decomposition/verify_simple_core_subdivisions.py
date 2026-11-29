"""Exercise the simple-core subdivision construction and its contact cases."""
from collections import Counter
from random import Random

from verify_alternating_spokes import edges_of
from verify_cycle_chains import glue
from verify_once_subdivided import decompose
from verify_pseudoforests import arcs, forest_paths, verify


def insert(host, cycle, vertices):
    contacts = [i for i, v in enumerate(host) if v in vertices]
    assert contacts
    i = contacts[0]
    left, right = host[:i+1], host[i:]
    v = host[i]
    j = cycle.index(v)
    step = next(t for t in (-1, 1) if cycle[(j+t) % len(cycle)] not in vertices)
    x = cycle[(j+step) % len(cycle)]
    # Place the single edge against the half that may contain other contacts.
    long_arc = max(arcs(cycle, v, x), key=len)
    ans = [left + long_arc[1:], [x] + right]
    assert all(len(p) == len(set(p)) for p in ans)
    return ans, len(contacts), i in (0, len(host)-1)


def check(n, edges, lengths, ts, forest, skeleton=None):
    fs, deg = forest_paths(len(ts), forest)
    skel, cycles = decompose(n, edges) if skeleton is None else skeleton
    routes = {}
    next_v = n
    for (x, y), k in zip(edges, lengths):
        mids = list(range(next_v, next_v+k))
        routes[x, y], routes[y, x] = [x, *mids, y], [y, *mids[::-1], x]
        next_v += k

    def lift(p):
        return [p[0]] + [v for e in zip(p, p[1:]) for v in routes[e][1:]]

    def rank(v):
        return deg[v] % 2 == 0, ts[v] == "U"

    def split(c, cand):
        cand = sorted(cand, key=rank)
        a, b = cand[:2]
        if not (deg[a] % 2 or deg[b] % 2):
            a, b = next(((x, y) for i, x in enumerate(cand) for y in cand[i+1:]
                         if ts[x] == ts[y] != "U"), (a, b))
        return arcs(c, a, b)

    # Group by connected core component; components may have no good piece.
    comp = list(range(n))
    for x, y in edges:
        a, b = comp[x], comp[y]
        comp = [a if t == b else t for t in comp]
    stats = Counter()
    parts = []
    for key in set(comp):
        local = [lift(p) for p in skel if comp[p[0]] == key]
        bad = []
        for c in cycles:
            if comp[c[0]] != key:
                continue
            cyc = lift(c + c[:1])[:-1]
            mids = [v for v in cyc if v >= n]
            if len(mids) == 3 and all(rank(v) == (True, True) for v in mids):
                bad.append((cyc, set(c)))
            else:
                local.extend(split(cyc, mids))
        stats["exceptions"] += len(bad)
        if bad and not local:
            cyc, u = bad.pop()
            local.extend(split(cyc, cyc))
            stats["seed"] += 1
            if not bad:
                stats["single"] += 1
        while bad:
            j, i = next((j, i) for j, (_, u) in enumerate(bad)
                        for i, p in enumerate(local) if u.intersection(p))
            cyc, u = bad.pop(j)
            new, contacts, endpoint = insert(local[i], cyc, u)
            local[i:i+1] = new
            stats[contacts] += 1
            stats["endpoint"] += endpoint
        parts.extend(local)
    paths, ns = glue(fs, parts, deg)
    graph = [frozenset(e) for e in forest]
    graph += [e for x, y in edges for e in edges_of(routes[x, y])]
    verify(ts, graph, paths)
    stats.update(paths=len(paths), splices=ns)
    return stats


def main():
    rng = Random(58306)
    count = Counter()
    for i in range(5000):
        n = rng.randint(3, 17)
        edges = [(x, y) for x in range(n) for y in range(x+1, n)
                 if rng.random() < .32]
        lengths = [1 if i % 3 else rng.choice((1, 1, 2, 3)) for _ in edges]
        typ = "UUUUOE" if i % 2 else "UOE"
        ts = [rng.choice(typ) for _ in range(n + sum(lengths))]
        forest = []
        for v in range(len(ts)):
            if rng.random() < .24:
                forest.append((v, len(ts)))
                ts.append(rng.choice("UOE"))
        count += check(n, edges, lengths, ts, forest)
    triples = [[0,1,2], [0,3,4], [0,5,6], [1,3,5],
               [1,4,6], [2,3,6], [2,4,5]]
    edges = [(x,y) for c in triples for x,y in zip(c,c[1:]+c[:1])]
    forced = check(7, edges, [1]*21, list("O"*7+"U"*21), [], ([], triples))
    assert forced["exceptions"] == 7 and forced["seed"] == 1
    tri = [0,1,2]
    edges = [(0,1),(1,2),(2,0),(0,3),(3,1),(1,4),(4,2)]
    forced2 = check(5, edges, [1]*7, list("O"*5+"U"*7), [],
                    ([[0,3,1,4,2]], [tri]))
    assert forced2[3] == 1
    assert all((count + forced + forced2)[k] for k in (1,2,3,"seed","single","endpoint"))
    print(dict(count))
    mixed = Counter()
    for _ in range(3500):
        n = rng.randint(5, 22)
        adj = [set() for _ in range(n)]
        def close(x, y):
            frontier = {x}
            for _ in range(3):
                frontier |= {v for u in frontier for v in adj[u]}
            return y in frontier
        edges = []
        pairs = [(x,y) for x in range(n) for y in range(x+1,n)]
        rng.shuffle(pairs)
        for x,y in pairs:
            if rng.random() < .55 and not close(x, y):
                edges.append((x,y))
                adj[x].add(y)
                adj[y].add(x)
        used = set()
        lengths = []
        for e in edges:
            if not used.intersection(e) and rng.random() < .8:
                used.update(e)
                lengths.append(0)
            else:
                lengths.append(rng.choice((1,1,1,2)))
        ts = [rng.choice("UUUOE") for _ in range(n + sum(lengths))]
        forest = []
        for v in range(len(ts)):
            if rng.random() < .13:
                forest.append((v, len(ts)))
                ts.append(rng.choice("UOE"))
        mixed += check(n, edges, lengths, ts, forest)
        mixed["direct"] += lengths.count(0)
    edges = [(i,(i+1)%6) for i in range(6)]
    assert check(6, edges, [0,1]*3, list("OOOOOOUUU"), [])["seed"] == 1
    print("mixed:", dict(mixed))
    print("K7 all-exceptional and forced three-contact fixtures passed")


if __name__ == "__main__":
    main()
