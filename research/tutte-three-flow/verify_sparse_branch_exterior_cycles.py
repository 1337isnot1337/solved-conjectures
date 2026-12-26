"""Check the six-pin threshold and actual conserving completions on a branching remainder."""

from heapq import heappop, heappush
from itertools import combinations, product
from random import Random

from verify_high_forest_socket_sums import native_demands, subsets, verify_span


def heawood_pair():
    edges = {(14*bank+p, 14*bank+7+(p+offset) % 7)
             for bank in range(2) for p in range(7) for offset in (0,1,3)}
    edges.add((0,14))
    graph = [set() for _ in range(28)]
    for u,v in edges:
        graph[u].add(v)
        graph[v].add(u)
    return graph


def least_cycle_weight(graph):
    weight = [int(len(row) <= 3) for row in graph]
    best = len(graph)+1
    for u,row in enumerate(graph):
        for v in row:
            if u >= v:
                continue
            distances = {u: weight[u]}
            queue = [(weight[u],u)]
            while queue:
                d,x = heappop(queue)
                if distances[x] < d:
                    continue
                if x == v:
                    best = min(best,d)
                    break
                for y in graph[x]:
                    if x == u and y == v:
                        continue
                    cost = d+weight[y]
                    if cost < distances.get(y,len(graph)+1):
                        distances[y] = cost
                        heappush(queue,(cost,y))
    return best


def verify_order_threshold(graph):
    # A component of a failing set also fails, and has at most six nonbranch sites.
    adjacency = [sum(1 << u for u in row) for row in graph]
    weak = sum(1 << u for u,row in enumerate(graph) if len(row) <= 3)
    layer = {1 << u for u in range(len(graph))}
    cyclic = 0
    min_cost = None
    for size in range(1,7+len(graph)-weak.bit_count()):
        next_layer = set()
        for bank in layer:
            rest = bank
            neighbors = 0
            degrees = []
            while rest:
                bit = rest & -rest
                a = adjacency[bit.bit_length()-1]
                neighbors |= a
                degrees.append((a & bank).bit_count())
                rest ^= bit
            if min(degrees) >= 2:
                cost = sum(max(0,4-d) for d in degrees)
                assert cost >= 7
                min_cost = cost if min_cost is None else min(cost,min_cost)
                cyclic += 1
            more = neighbors & ~bank
            while more:
                bit = more & -more
                enlarged = bank | bit
                if (enlarged & weak).bit_count() <= 6:
                    next_layer.add(enlarged)
                more ^= bit
        layer = next_layer
    assert cyclic > 0
    return cyclic,min_cost


def completion(graph, pins):
    n = len(graph)
    ordinary = {}
    legs = pins.copy()
    counts = [sum(site == v for site,_ in pins) for v in range(n)]
    active = {v for v,row in enumerate(graph) if len(row) >= 4 or counts[v]}
    remaining = active.copy()
    removed = []
    while remaining:
        v = next((u for u in remaining if len(remaining & graph[u])+counts[u] <= 3), None)
        assert v is not None
        removed.append(v)
        remaining.remove(v)
    for v in list(reversed(removed))+sorted(set(range(n))-active):
        neighbors = sorted(graph[v])
        boundary = [(v,i) for i in range(5-len(neighbors))]
        rhs = -sum(ordinary.get((v,u),0) for u in neighbors)-sum(legs.get(a,0) for a in boundary)
        new_edges = [u for u in neighbors if (v,u) not in ordinary]
        new_legs = [a for a in boundary if a not in legs]
        length = len(new_edges)+len(new_legs)
        assignment = next(bits for bits in product((1,-1),repeat=length) if (sum(bits)-rhs) % 3 == 0)
        for u,z in zip(new_edges,assignment):
            ordinary[v,u],ordinary[u,v] = z,-z
        legs.update(zip(new_legs,assignment[len(new_edges):]))
    assert all(legs[a] == z for a,z in pins.items())
    for v,row in enumerate(graph):
        total = sum(ordinary[v,u] for u in row)+sum(legs[v,i] for i in range(5-len(row)))
        assert total % 3 == 0 and all(ordinary[v,u] == -ordinary[u,v] for u in row)


def dense_branch_family(k):
    graph = [set() for _ in range(7*k)]
    for i in range(k):
        for a in range(3):
            for b in range(4):
                j = (i+1) % k if (a,b) == (0,0) else i
                u,v = 7*i+a,7*j+3+b
                graph[u].add(v)
                graph[v].add(u)
    branches = {u for u,row in enumerate(graph) if len(row) == 4}
    assert len(branches) == 3*k and all(not (graph[u] & branches) for u in branches)
    assert least_cycle_weight(graph) == 2
    for u,row in enumerate(graph[:]):
        if len(row) == 3:
            row.add(len(graph))
            graph.append({u})
    assert all(len(row) in (1,4) for row in graph)
    return graph


def check_small_dense_family():
    graph = dense_branch_family(1)
    n = len(graph)
    edges = [(u,v) for u,row in enumerate(graph) for v in row if u < v]
    sockets = tuple(5-len(row) for row in graph)
    demands = native_demands(n,edges,sockets)
    verify_span(n,edges,sockets,demands)
    probes = {tuple(int(u in bank) for u in range(n)) for k in (1,2,3)
              for bank in combinations(range(n),k)}
    probes.update(tuple(s if u in bank else 0 for u,s in enumerate(sockets)) for k in (1,2,3)
                  for bank in combinations(range(n),k))
    return subsets(n,edges,sockets,demands,probes)


if __name__ == '__main__':
    graph = heawood_pair()
    assert sorted(len(row) for row in graph) == [3]*26+[4]*2
    assert least_cycle_weight(graph) == 5
    cyclic,cost = verify_order_threshold(graph)
    rng = Random(375)
    all_legs = [(u,i) for u,row in enumerate(graph) for i in range(5-len(row))]
    for i in range(1000):
        selected = rng.sample(all_legs,i % 7)
        completion(graph,{a: rng.choice((1,-1)) for a in selected})
    print(f'Weighted cycle minimum 5, {cyclic} connected minimum-degree-two masks, minimum order-obstruction cost {cost}')
    print('1,000 physical current completions with up to six prescribed legs passed')
    dense_branch_family(2)
    dense_branch_family(7)
    print(f'Full physical rank and {check_small_dense_family()} marked profiles passed on the positive-density branch family')
