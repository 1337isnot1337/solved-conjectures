"""Amalgamate pair witnesses and check their ribbon genera independently.

Run from the route-test folder after building short. No graph-drawing
library or constraint solver is used. The six witnesses for a retained
map give partial comparisons on each of twelve edges. Merge these
comparisons, restrict the resulting rotation system, and count face walks.
"""
from collections import Counter, defaultdict
from itertools import combinations, product
from pathlib import Path
from routes import crossing, opposite, pair_cores, Route
from export import touching, orbit
from window import normal_faces
from orders import common_order, trace_routes


def endpoints(n):
    h = n+2
    return ([(i, (i+1) % n) for i in range(n)] + [(0, n), (0, n+1)]
            + [(n, h), (h, h+1), (h+1, h+2), (h+2, n+1)])


def normalize(row):
    row = tuple(row)
    p = row.index(min(row))
    return row[p:] + row[:p]


def decode(panel, rename, ends):
    """Trace each labelled edge directly in a pair drawing."""
    panel.audit()
    around = {}
    for f in panel.faces:
        for d, nxt in zip(f, f[1:]+f[:1]):
            around[opposite(d)] = nxt
    branches = defaultdict(list)
    for d in around:
        branches[d[0], d[2]].append(d)
    rename_cross = {}
    for u,v in combinations(sorted(rename), 2):
        rename_cross[crossing(u,v)] = crossing(rename[u], rename[v])
    signs, words = {}, {}
    for e, label in rename.items():
        x,y = ends[label]
        (d,) = branches[x,e]
        route = []
        while True:
            assert d not in signs
            signs[d] = (label,1)
            signs[opposite(d)] = (label,-1)
            if d[1] == y:
                break
            assert d[1] < 0
            route.append(rename_cross[d[1]])
            (d,) = [t for t in branches[d[1],e] if t != opposite(d)]
        words[label] = tuple(route)
    assert set(signs) == set(around)
    rotations = {}
    for d in around:
        vertex = d[0]
        x = rename_cross[vertex] if vertex < 0 else vertex
        if x >= 0 and x != 0 or x in rotations:
            continue
        ring = [signs[d]]
        t = around[d]
        while t != d:
            ring.append(signs[t])
            t = around[t]
        assert len(ring) == 4
        if x < 0:
            assert ring[0][0] == ring[2][0] and ring[1][0] == ring[3][0]
        rotations[x] = normalize(ring)
    return words, rotations


def merge_orders(fragments, required):
    """All linear extensions of the comparisons supplied by the pairs."""
    before = {v:set() for v in required}
    for seq in fragments:
        assert len(set(seq)) == len(seq)
        for a,b in zip(seq,seq[1:]):
            before[b].add(a)
    def search(prefix, left):
        if not left:
            yield prefix
            return
        for v in sorted(left):
            if not before[v] & left:
                yield from search(prefix+(v,), left-{v})
    yield from search((), set(required))


def genus(words, rotations, ends, use):
    """Follow the faces of the induced oriented map."""
    keep = {crossing(i,j) for i,j in combinations(sorted(use),2)
            if not set(ends[i]) & set(ends[j])}
    around = defaultdict(list)
    reverse = {}
    for e in sorted(use):
        x,y = ends[e]
        step = [x] + [a for a in words[e] if a in keep] + [y]
        for u,v in zip(step,step[1:]):
            a,b = (u,e,1), (v,e,-1)
            assert a not in reverse and b not in reverse
            reverse[a], reverse[b] = b,a
            around[u].append((e,1))
            around[v].append((e,-1))
    turn = {}
    for x,row in around.items():
        if len(row)>2:
            assert x in rotations
            restricted = [p for p in rotations[x] if p[0] in use]
            assert set(restricted) == set(row)
            row = restricted
        for a,b in zip(row, row[1:]+row[:1]):
            turn[(x,*a)] = (x,*b)
    pending = set(reverse)
    faces = 0
    while pending:
        faces += 1
        d = start = next(iter(pending))
        while d in pending:
            pending.remove(d)
            d = turn[reverse[d]]
        assert d == start
    # Each pair of original edges meets. The planarization is connected.
    deficit = 2-len(around)+len(reverse)//2-faces
    assert deficit >= 0 and deficit % 2 == 0
    return deficit//2


def records(base, n, rs, assigned, stats):
    h = n+2
    ends = endpoints(n)
    m = len(ends)
    fragments = defaultdict(list)
    rotations = {}
    selected = []
    for i,j,r in assigned:
        a,b = h+i, h+j
        panel,_ = base.draw(rs[i], *ends[a], h)
        # all_lifts used private names h and h+1 for the first
        # added edge's free tips. Restore the actual path labels.
        vtx = {h+1:ends[a][1]}
        if i:
            vtx[h] = ends[a][0]
        def bank(d):
            if d is None:
                return None
            u,v,e = d
            return vtx.get(u,u), vtx.get(v,v), e
        restored = Route(bank(r.first), tuple(map(bank,r.sides)), bank(r.last))
        both,_ = panel.draw(restored, *ends[b], h+1)
        rename = {e:e for e in range(h)}
        rename[h],rename[h+1] = a,b
        words, local = decode(both, rename, ends)
        for x, row in local.items():
            assert rotations.setdefault(x,row) == row
        for e,word in words.items():
            fragments[e].append(word)
        selected.append((words,local))
    assert len(selected) == 6
    required = [set() for _ in range(m)]
    for i,j in combinations(range(m),2):
        if not set(ends[i]) & set(ends[j]):
            x = crossing(i,j)
            required[i].add(x)
            required[j].add(x)
            assert x in rotations
    choices = []
    for e in range(m):
        assert set().union(*fragments[e]) == required[e]
        words = list(merge_orders(fragments[e],required[e]))
        assert words
        if e < h:
            assert len(words) == 1
        choices.append(words)
    for full in product(*choices):
        for words, local in selected:
            for e, word in words.items():
                keep = set(word)
                assert tuple(x for x in full[e] if x in keep) == word
            assert genus(full, rotations, ends, set(words)) == 0
            stats["pair restrictions"] += 1
        yield full, rotations


def main():
    stats, profiles = Counter(), Counter()
    n = 6
    h = n+2
    covered, seen = set(), set()
    for i,g in enumerate(pair_cores(n,stats,True)):
        if not touching(g,n):
            continue
        key = normal_faces(g)
        assert key not in seen
        seen.add(key)
        if key in covered:
            continue
        rs = trace_routes(g,i,n,str(Path(__file__).resolve().with_name("short")))
        assigned = common_order(g,n,rs,stats)
        assert assigned
        choices = []
        for full, rot in records(g,n,rs,assigned,stats):
            stats["amalgamations"] += 1
            triple = [genus(full, rot, endpoints(n), set(range(h+4))-{e})
                      for e in range(h,h+4)]
            total = genus(full, rot, endpoints(n), set(range(h+4)))
            assert total > 0
            assert max(triple) <= total
            choices.append((sum(t>0 for t in triple),total))
        assert choices
        profiles[min(choices)] += 1
        stats["compatible maps"] += 1
        relatives = set(orbit(g,n))
        assert key in relatives and not relatives & covered
        covered.update(relatives)
    assert seen == covered and len(seen) == 728
    print(dict(stats), "checked", len(seen))
    print("best (nonplanar triples, genus) for selected pairs", sorted(profiles.items()))


if __name__ == "__main__":
    main()
