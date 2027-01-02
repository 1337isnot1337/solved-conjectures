"""Opened Eulerian hosts, exact directed cuts and nonzero physical diamond lifts."""

from collections import Counter, deque
from itertools import combinations, product

from verify_diamond_network_smoothing import physical_gate


def torus(side):
    return [(side*y+x, side*y+(x+1) % side)
            for y in range(side) for x in range(side)] + [
                (side*y+x, side*((y+1) % side)+x)
                for y in range(side) for x in range(side)]


def cut_replay():
    edges = torus(4)
    cuts = []
    for mask in range(1, (1<<16)-1):
        size = mask.bit_count()
        if size > 8:
            continue
        out = sum(1<<j for j,(u,v) in enumerate(edges) if mask>>u & 1 and not mask>>v & 1)
        inc = sum(1<<j for j,(u,v) in enumerate(edges) if mask>>v & 1 and not mask>>u & 1)
        assert out.bit_count() == inc.bit_count() >= 2 and 2*out.bit_count() >= size
        cuts.append((size,out,inc))
    checks = 0
    for opened in [(j,) for j in range(len(edges))] + [(0,10), (0,10,25), (2,8,15,21)]:
        deleted = sum(1<<j for j in opened)
        for size,out,inc in cuts:
            lost = ((out | inc) & deleted).bit_count()
            if lost <= 1 or 4*lost <= size:
                assert 4*min((out & ~deleted).bit_count(), (inc & ~deleted).bit_count()) >= size
                checks += 1
    return len(cuts), checks


def packing(n, edges, roots):
    adj = [[] for _ in range(n)]
    for u,v in edges:
        adj[u].append(v)
    used = set()
    rings = []
    for i,root in enumerate(roots):
        blocked = used | set(roots[i+1:])
        pred = {root: None}
        fringe = deque([root])
        ring = []
        while fringe and not ring:
            u = fringe.popleft()
            for v in adj[u]:
                if v in blocked:
                    continue
                if v == root:
                    ring = [u]
                    while ring[-1] != root:
                        ring.append(pred[ring[-1]])
                    ring.reverse()
                    break
                if v not in pred:
                    pred[v] = u
                    fringe.append(v)
        if not ring:
            return []
        assert used.isdisjoint(ring) and len(set(ring)) == len(ring)
        rings.append(ring)
        used.update(ring)
    return rings


def boundary_replay(n, edges, opens, rings, gates):
    ring_sites = set().union(*rings)
    groups = list(rings) + [[v] for v in range(n) if v not in ring_sites]
    group = {v:i for i,members in enumerate(groups) for v in members}
    root = group[opens[-1][0]]
    inside = set(edges) - set(opens)
    ins = [[e for e in edges if e[1] == v] for v in range(n)]
    outs = [[e for e in edges if e[0] == v] for v in range(n)]
    parent = {root: None}
    order = [root]
    for block in order:
        for u,v in inside:
            if group[v] == block and group[u] not in parent:
                parent[group[u]] = (u,v)
                order.append(group[u])
    assert len(order) == len(groups)
    cycle_rows = []
    for ring in rings:
        local = []
        for j,v in enumerate(ring):
            before = ring[j-1],v
            after = v,ring[(j+1) % len(ring)]
            assert before in inside and after in inside
            ai, = set(ins[v]) - {before}
            bo, = set(outs[v]) - {after}
            local.append((ai,bo,after))
        cycle_rows.append(local)

    words = list(product(range(3), repeat=len(opens)))
    checked = 0
    for x in words:
        for y in words:
            if (sum(x)-sum(y)) % 3:
                continue
            incoming, outgoing = dict(zip(opens,x)), dict(zip(opens,y))
            current = dict.fromkeys(inside,0)
            balance = [0]*len(groups)
            for e in opens:
                balance[group[e[0]]] -= outgoing[e]
                balance[group[e[1]]] += incoming[e]
            for block in reversed(order[1:]):
                wire = parent[block]
                current[wire] = balance[block] % 3
                balance[group[wire[1]]] += balance[block]
            assert balance[root] % 3 == 0
            for local in cycle_rows:
                for shift in range(3):
                    z = shift
                    for ei,eo,after in local:
                        a = incoming[ei] if ei in incoming else current[ei]
                        b = outgoing[eo] if eo in outgoing else current[eo]
                        nxt = (z+a-b) % 3
                        if (z,a,nxt,b) not in gates:
                            break
                        current[after] = nxt
                        z = nxt
                    else:
                        assert z == shift
                        break
                else:
                    raise AssertionError('No physical cycle shift')
            for v in range(n):
                a = tuple(incoming[e] if e in incoming else current[e] for e in ins[v])
                b = tuple(outgoing[e] if e in outgoing else current[e] for e in outs[v])
                assert a+b in gates
            checked += 1
    return checked


def main():
    shores, comparisons = cut_replay()
    gates = physical_gate()
    cases = Counter()
    count = 0
    for side,t,limit in [(4,3,8),(5,4,3)]:
        edges = torus(side)
        for opens in combinations(edges,t):
            owners = [u for u,v in opens]
            if len(set(owners)) < t or len({v for u,v in opens}) < t:
                continue
            rings = packing(side**2, [e for e in edges if e not in opens], owners[:-1])
            if len(rings) != t-1:
                continue
            on_ring = any(owners[-1] in ring for ring in rings)
            if cases[side,on_ring] >= limit:
                continue
            checked = boundary_replay(side**2,edges,opens,rings,gates)
            assert checked == 3**(2*t-1)
            count += checked
            cases[side,on_ring] += 1
            if min(cases[side,True],cases[side,False]) >= limit:
                break
        assert cases[side,True] == cases[side,False] == limit
    print(f'{shores} smaller shores; {comparisons} opened directed cut bounds')
    print(f'{sum(cases.values())} opened Eulerian hosts; {count} balanced physical words')


if __name__ == '__main__':
    main()
