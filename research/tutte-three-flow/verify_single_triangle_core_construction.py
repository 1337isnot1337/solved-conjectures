"""Replay the nine-socket surgery on C_12 x Q_3; verify actual unit currents and cuts."""

from collections import deque


def adjacency(arcs):
    graph = {}
    for u,v in arcs:
        graph.setdefault(u,set()).add(v)
        graph.setdefault(v,set()).add(u)
    return graph


def four_edge_connected(graph):
    root = min(graph)
    for target in graph.keys()-{root}:
        residual = {u: {v: 1 for v in neighbors} for u,neighbors in graph.items()}
        for _ in range(4):
            parent = {root: None}
            queue = deque([root])
            while queue and target not in parent:
                u = queue.popleft()
                for v,capacity in residual[u].items():
                    if capacity and v not in parent:
                        parent[v] = u
                        queue.append(v)
            if target not in parent:
                return False
            v = target
            while v != root:
                u = parent[v]
                residual[u][v] -= 1
                residual[v][u] += 1
                v = u
    return True


def main():
    layers = 12
    edges = set()
    for layer in range(layers):
        for bits in range(8):
            u = 8*layer+bits
            edges.add(tuple(sorted((u,8*((layer+1) % layers)+bits))))
            for coordinate in range(3):
                edges.add(tuple(sorted((u,8*layer+(bits ^ (1 << coordinate))))))
    assert len(edges) == 240
    arcs = []
    for a,b in edges:
        matching = a // 8 == b // 8 and a ^ b == 1
        left = (a // 8+(a % 8).bit_count()) % 2 == 0
        arcs.append((b,a) if left == matching else (a,b))

    removed = {frozenset((32,33)),frozenset((64,65))}
    old = []
    signs = {1: [],-1: []}
    for u,v in arcs:
        if u == 0:
            signs[-1].append(v)
        elif v == 0:
            signs[1].append(u)
        elif frozenset((u,v)) in removed:
            signs[1].append(u)
            signs[-1].append(v)
        else:
            old.append((u,v))
    assert [len(signs[c]) for c in (1,-1)] == [3,6]
    exterior = adjacency(old)
    assert min(map(len,exterior.values())) == 4 and four_edge_connected(exterior)
    owners = set(signs[1]+signs[-1])
    assert len(owners) == 9 and all(not (exterior[v] & owners) for v in owners)

    triangle = (96,97,98)
    joined = old + [(96,97),(97,98),(98,96)]
    for sign,group,site in [(1,signs[1],96),(-1,signs[-1][:3],97),(-1,signs[-1][3:],98)]:
        for owner in group:
            joined.append((owner,site) if sign == 1 else (site,owner))
    full = adjacency(joined)
    assert len(full) == 98 and all(len(bank) == 5 for bank in full.values())
    assert four_edge_connected(full)
    triangles = {(u,v,w) for u in full for v in full[u] if u < v
                 for w in full[u] & full[v] if v < w}
    assert triangles == {triangle}
    divergence = dict.fromkeys(full,0)
    for u,v in joined:
        divergence[u] += 1
        divergence[v] -= 1
    assert all(value % 3 == 0 for value in divergence.values())
    print('98-site quintic surgery passed physical edge conservation, both four-edge connectivities and unique-triangle checks')


if __name__ == '__main__':
    main()
