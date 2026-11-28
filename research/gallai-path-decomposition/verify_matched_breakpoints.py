"""Verify Hall reservations and pooled-budget witnesses for Gallai lifts."""

from collections import defaultdict
from random import Random

from verify_alternating_spokes import edges_of
from verify_pseudoforests import arcs, forest_paths, pair_cost, verify


def select(cycles, types):
    slots = []
    for cycle in cycles:
        if len(cycle) >= 8:
            slots += [cycle]*4
        else:
            dominated = [x for x in cycle if types[x] != "U"]
            assert len(cycle) == 6 and len(dominated) >= 2
            slots += [dominated, cycle, cycle]
    owner = {}
    def augment(i, seen):
        for x in slots[i]:
            if x in seen:
                continue
            seen.add(x)
            if x not in owner or augment(owner[x], seen):
                owner[x] = i
                return True
        return False
    for i in range(len(slots)):
        assert augment(i, set())
    chosen = {i:x for x, i in owner.items()}
    offset = 0
    for cycle in cycles:
        count = 4 if len(cycle) >= 8 else 3
        block = [chosen[i] for i in range(offset,offset+count)]
        assert all(x in cycle for x in block)
        assert count == 4 or any(types[x] != "U" for x in block)
        yield block
        offset += count


def circulant(n, radius, offset):
    return {tuple(sorted((offset+x, offset+(x+j)%n)))
            for x in range(n) for j in range(1,radius+1)}


def fixture(rng):
    a, b = rng.randint(7,12), rng.randint(9,14)
    edges = circulant(a,3,0) | circulant(b,4,a)
    edges.remove((0,1))
    edges.remove((a,a+1))
    edges.update([(0,a),(1,a+1)])
    incidences = defaultdict(list)
    types = []
    for i,(x,y) in enumerate(sorted(edges)):
        incidences[x].append(i)
        incidences[y].append(i)
        types.append(rng.choice("OEEO"))
    cycles = list(incidences.values())
    for c in cycles:
        rng.shuffle(c)
    membership = defaultdict(list)
    for i,c in enumerate(cycles):
        for x in c:
            membership[x].append(i)
    assert all(len(v) == 2 for v in membership.values())
    dom = list(map(len,cycles))
    order = list(range(len(types)))
    rng.shuffle(order)
    for x in order:
        if rng.random() < 0.65 and all(dom[i] > 2 for i in membership[x]):
            types[x] = "U"
            for i in membership[x]:
                dom[i] -= 1
    return cycles, types


def main():
    rng = Random(583)
    arc_count = 0
    for _ in range(900):
        cycles, types = fixture(rng)
        reserve = list(select(cycles,types))
        assert len(set(sum(reserve,[]))) == sum(map(len,reserve))
        paths = []
        graph = []
        for c,r in zip(cycles,reserve):
            x,y = min(((x,y) for j,x in enumerate(r) for y in r[j+1:]),
                      key=lambda xy:pair_cost(*(types[v] for v in xy)))
            assert pair_cost(types[x],types[y]) <= sum(types[v] == "U" for v in r)
            paths.extend(arcs(c,x,y))
            graph.extend(edges_of(c+[c[0]]))
        assert len(graph) == len(set(graph))
        verify(types,graph,paths)
        arc_count += len(paths)
    for t in range(1,81):
        types = ["O"]+list("OE"*t)+["U"]*t+["O"]
        forest_line = [0,*range(2*t+1,len(types))]
        forest = list(zip(forest_line,forest_line[1:]))
        paths, degrees = forest_paths(len(types),forest)
        graph = edges_of(forest_line)
        for j in range(t):
            x,y = 1+2*j,2+2*j
            c = [0,x,y]
            assert [v for v in c if degrees[v]%2 == 0] == [x,y]
            assert pair_cost(types[x],types[y]) == 1
            graph.extend(edges_of(c+[0]))
            paths.extend(arcs(c,x,y))
        verify(types,graph,paths)
    print(f"900 all-overlap systems, {arc_count:,} arcs; 80 pooled-budget witnesses")


if __name__ == "__main__":
    main()
