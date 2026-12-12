"""Check socket sums with constrained high sites and exact rooted flow identities."""

from functools import cache
from itertools import permutations, product

from verify_subcubic_socket_sums import partial_sums, reachable, unit_sums


def connected_graphs():
    """Generate each connected graph on at most six sites by leaf-set extension."""
    current = {(): ()}
    for n in range(1, 7):
        for edges in current.values():
            yield n, edges
        if n == 6:
            break
        new = {}
        permutations_n = list(permutations(range(n + 1)))
        for edges in current.values():
            for mask in range(1, 1 << n):
                extension = edges + tuple((i, n) for i in range(n) if mask & (1 << i))
                key = tuple(sorted(extension))
                if key in new:
                    continue
                for pi in permutations_n:
                    copy = tuple(sorted(tuple(sorted((pi[a], pi[b]))) for a,b in extension))
                    new[copy] = key
        representatives = set(new.values())
        current = {key: key for key in representatives}


def eligible(n, edges):
    degree = [sum(v in e for e in edges) for v in range(n)]
    high = {v for v in range(n) if degree[v] >= 4}
    high_edges = tuple((a,b) for a,b in edges if a in high and b in high)
    avoid_sets = [set()] + [
        {w for w in high if tuple(sorted((v,w))) in edges}
        for v in range(n) if degree[v] == 3
    ]
    for excluded in avoid_sets:
        for mask in range(1 << len(high_edges)):
            ends = [v for i,e in enumerate(high_edges) if mask & (1 << i) for v in e]
            if len(set(ends)) != len(ends):
                continue
            blocks = {v: v for v in high}
            for i,(u,v) in enumerate(high_edges):
                if mask & (1 << i):
                    continue
                a,b = blocks[u],blocks[v]
                if a == b:
                    break
                blocks = {x: a if y == b else y for x,y in blocks.items()}
            else:
                special = excluded.intersection(ends)
                if len({blocks[v] for v in special}) == len(special):
                    break
        else:
            return False
    return True


def degeneracy_condition(n, edges, protect=False):
    neighbors = [{w for edge in edges if v in edge for w in edge if w != v} for v in range(n)]
    high = {u for u, adj in enumerate(neighbors) if len(adj) >= 4}
    protected_sets = [set()]
    if protect:
        protected_sets.extend(adj for adj in neighbors if len(adj) == 3)
    for protected in protected_sets:
        remaining = high.copy()
        while remaining:
            vertex = next((u for u in remaining if len(neighbors[u] & remaining) <= 2 - (u in protected)), None)
            if vertex is None:
                return False
            remaining.remove(vertex)
    return True


def native_demands(n, edges, sockets):
    demands = set()
    for signs in product((1,-1), repeat=len(edges)):
        needs = [0] * n
        for (u,v), signs_uv in zip(edges,signs):
            needs[u] -= signs_uv
            needs[v] += signs_uv
        values = tuple(x % 3 for x in needs)
        if all(t in unit_sums(s) for t,s in zip(values,sockets)):
            demands.add(values)
    assert demands
    return demands


@cache
def words(length, residue):
    return [w for w in product((1,2), repeat=length) if sum(w) % 3 == residue]


def verify_span(n, edges, sockets, demands):
    basis = {}
    target = sum(sockets) - 1

    def add(row):
        for i in range(len(row)):
            if not row[i]:
                continue
            if i not in basis:
                basis[i] = tuple((v * row[i]) % 3 for v in row)
                return
            scale = row[i]
            row = [(v - scale * w) % 3 for v,w in zip(row,basis[i])]

    for demand in demands:
        choices = [words(k,t) for k,t in zip(sockets,demand)]
        first = [group[0] for group in choices]
        add([x for group in first for x in group])
        for i,group in enumerate(choices):
            for word in group[1:]:
                changed = first.copy()
                changed[i] = word
                add([x for local in changed for x in local])
        if len(basis) == target:
            return
    assert len(basis) == target, (n,edges,len(basis),target)


def subsets(n, edges, sockets, demands, probes=None):
    bridges = set()
    for edge in edges:
        shore = reachable(edges, edge)
        if len(shore) < n:
            for bank in (shore, set(range(n)) - shore):
                bridges.add(tuple(s if v in bank else 0 for v,s in enumerate(sockets)))

    tested = 0
    if probes is None:
        probes = product(*(range(s+1) for s in sockets))
    for counts in probes:
        p = sum(counts)
        if p in (0,sum(sockets)):
            continue
        actual = set()
        for row in demands:
            values = {0}
            for k,s,t in zip(counts,sockets,row):
                values = {(x+y) % 3 for x in values for y in partial_sums(k,s-k,t)}
                if len(values) == 3:
                    break
            actual.update(values)
            if len(actual) == 3:
                break
        full = min(p,sum(sockets)-p) >= 2 and counts not in bridges
        assert actual == ({0,1,2} if full else {1,2}), (edges,counts,actual)
        tested += 1
    return tested


def check_rooted_algebra():
    units = (1,2)
    for free in (3,4,5):
        for demand in range(3):
            for k in range(free+1):
                total = {
                    sum(word[:k]) % 3 for word in product(units,repeat=free)
                    if sum(word) % 3 == demand
                }
                if min(k,free-k) >= 2:
                    expected = {0,1,2}
                elif k == 0:
                    expected = {0}
                elif k == free:
                    expected = {demand}
                elif k == 1:
                    expected = {1,2}
                else:
                    expected = {(demand-x) % 3 for x in units}
                assert total == expected


def verify_strict_example():
    # K_{2,4} requires three deletions to a forest, but every matching has size at most two.
    spokes = list(range(2,6))
    edges = [(hub,v) for hub in (0,1) for v in spokes]
    for i, v in enumerate(spokes):
        edges.extend(((v,6+i),(spokes[(i+1) % 4],6+i)))
    sockets = (1,) * 6 + (3,) * 4
    assert not eligible(10,edges)
    assert degeneracy_condition(10,edges,protect=True)
    demands = native_demands(10,edges,sockets)
    verify_span(10,edges,sockets,demands)
    probes = set()
    for i in range(10):
        for j in range(i,10):
            row = [0] * 10
            row[i] = 1
            row[j] = min(sockets[j],row[j]+1)
            probes.add(tuple(row))
        probes.add(tuple(s if k <= i else 0 for k,s in enumerate(sockets)))
    return subsets(10,edges,sockets,demands,probes)


if __name__ == '__main__':
    check_rooted_algebra()
    graph_count = [0] * 7
    rank_count = protected_count = profiles = 0
    for n,edges in connected_graphs():
        graph_count[n] += 1
        sockets = tuple(5 - sum(v in edge for edge in edges) for v in range(n))
        if min(sockets) >= 2:
            continue  # The companion verifier checks all subcubic profiles through five sites.
        baseline = degeneracy_condition(n, edges)
        protected = degeneracy_condition(n, edges, protect=True)
        assert not eligible(n,edges) or protected
        if baseline:
            demands = native_demands(n,edges,sockets)
            verify_span(n,edges,sockets,demands)
            rank_count += 1
            if protected:
                protected_count += 1
                profiles += subsets(n,edges,sockets,demands)
    assert graph_count[1:] == [1,1,2,6,21,112]
    strict_profiles = verify_strict_example()
    print(f'Full span and {strict_profiles} socket profiles passed on the ten-site example beyond decycling matchings')
    print(f'Physical full boundary span passed on {rank_count} connected high-containing graphs through order six')
    print(f'Rooted majority identities and {profiles} socket profiles on all {protected_count} eligible high-containing connected graphs through order six passed')
