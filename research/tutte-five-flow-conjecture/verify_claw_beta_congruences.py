"""Exact flow counts and graphic beta residues for the claw parity test."""

from collections import defaultdict
from math import comb, factorial


def edge(a, b):
    return tuple(sorted((a, b)))


def neighbors(edges, v):
    return sorted(b if a == v else a for a, b in edges if v in (a, b))


def vertices(edges):
    return set().union(*edges)


def flower():
    result = set()
    for i in range(5):
        j = (i+1) % 5
        result.update(edge(4*i, 4*i+k) for k in (1, 2, 3))
        result.update((edge(4*i+1, 4*j+1), edge(4*i+2, 4*j+3), edge(4*i+3, 4*j+2)))
    return result


def petersen(offset):
    return {edge(a+offset, b+offset) for i in range(5) for a, b in
            ((i, (i+1) % 5), (i, 5+i), (5+i, 5+(i+2) % 5))}


def blanusa():
    left = petersen(0) - {edge(0, 1), edge(3, 8)}
    right = {e for e in petersen(10) if 10 not in e and 11 not in e}
    return left | right | {edge(0, 14), edge(1, 15), edge(3, 12), edge(8, 16)}


def heawood():
    return {edge(i, 7+(i+j) % 7) for i in range(7) for j in (0, 1, 3)}


def flow_count(edges, modulus, stop_at_one=False):
    incidence = defaultdict(list)
    for i, (a, b) in enumerate(sorted(edges)):
        incidence[a].append((i, 1))
        incidence[b].append((i, -1))

    def visit(currents):
        currents = currents.copy()
        while True:
            forced = choice = None
            least = 4
            for star in incidence.values():
                total = 0
                free = []
                for i, sign in star:
                    if i in currents:
                        total += sign*currents[i]
                    else:
                        free.append((i, sign))
                if not free and total % modulus:
                    return 0
                if len(free) == 1:
                    i, sign = free[0]
                    x = -sign*total % modulus
                    if not x:
                        return 0
                    forced = (i, x)
                elif 1 < len(free) < least:
                    least, choice = len(free), free[0][0]
            if forced is None:
                break
            currents[forced[0]] = forced[1]
        if choice is None:
            return 1
        count = 0
        for x in range(1, modulus):
            currents[choice] = x
            count += visit(currents)
            if count and stop_at_one:
                return 1
        return count

    return visit({})


def offset(edges, n):
    return {edge(a+n, b+n) for a, b in edges}


def join(left, a, right, b):
    seam = {edge(i, j) for i, j in zip(neighbors(left, a), neighbors(right, b))}
    return {e for e in left if a not in e} | {e for e in right if b not in e} | seam


def girth_and_bridgeless(edges):
    lengths = []
    for a,b in edges:
        graph = edges-{(a,b)}
        seen = front = {a}
        distance = 0
        while b not in front:
            front = {w for v in front for w in neighbors(graph,v)}-seen
            assert front, "bridge"
            seen = seen | front
            distance += 1
        lengths.append(1+distance)
    return min(lengths)


def recolor_partition(colors):
    labels = {}
    return tuple(labels.setdefault(c, len(labels)) for c in colors)


def proper_counts(edges, order):
    """Count colorings by 2..5 labeled colors, sharing the frontier transitions."""
    adjacency = {v: set(neighbors(edges, v)) for v in order}
    frontier = []
    unseen = set(order)
    states = {(): (1, 1, 1, 1)}
    for site in order:
        unseen.remove(site)
        adjacent = [i for i, v in enumerate(frontier) if v in adjacency[site]]
        next_frontier = frontier + [site]
        keep = [i for i, v in enumerate(next_frontier) if adjacency[v] & unseen]
        next_states = defaultdict(lambda: [0]*4)
        for pattern, weights in states.items():
            used = 1+max(pattern, default=-1)
            forbidden = {pattern[i] for i in adjacent}
            for color in range(min(5, used+1)):
                if color in forbidden:
                    continue
                extended = (*pattern, color)
                reduced = recolor_partition(extended[i] for i in keep)
                vals = next_states[reduced]
                for i, weight in enumerate(weights):
                    choices = 1 if color < used else max(0, 2+i-used)
                    vals[i] += choices*weight
        frontier = [next_frontier[i] for i in keep]
        states = next_states
    return states[()]


def beta_mod_24(edges, order):
    counts = [0, 0, *proper_counts(edges, order)]
    partitions = [0]*6
    for q in range(2, 6):
        previous = sum(comb(q,k)*factorial(k)*partitions[k] for k in range(q))
        partitions[q], remainder = divmod(counts[q]-previous, factorial(q))
        assert remainder == 0
    derivative = partitions[2]-partitions[3]+2*partitions[4]-6*partitions[5]
    return (-1)**len(order)*derivative % 24


def check():
    j, h, b = flower(), heawood(), blanusa()
    for g in (j, h, b):
        for e in g:
            assert flow_count(g-{e}, 3) == 0
            assert flow_count(g-{e}, 5, stop_at_one=True)
    totals = [flow_count(g, 5) for g in (j, h, b)]
    assert totals == [16200, 1692, 6240]
    assert flow_count(j, 4) == flow_count(b, 4) == 0
    assert [flow_count(b-{e}, 5) for e in ((12, 13), (13, 18))] == [3120, 3240]
    intermediate = join(j, 0, offset(h, 20), 20)
    # Point 0 and line 2 (site 9) are not incident in the Heawood graph.
    graph = join(intermediate, 29, offset(b, 40), 45)
    assert len(vertices(graph)) == 48 and all(len(neighbors(graph,v)) == 3 for v in vertices(graph))
    assert girth_and_bridgeless(graph) == 5
    target = [(52, 53), (53, 58)]
    crossed = []
    for bport in (55, 56):
        crossed.append((graph-{edge(52,57), edge(58,bport)}) | {edge(52,bport),edge(58,57)})
    # Sweep each component in turn, using the natural cyclic order of its fibers.
    order = sorted(vertices(graph))
    mids = [p for i in range(7) for p in (20+i,27+i) if p in order]
    order = [p for p in order if p<20] + mids + [p for p in order if p>=40]
    residues = [beta_mod_24(graph-{e}, order) for e in target]
    altered = [beta_mod_24(q, order) for q in crossed]
    assert residues == [0, 12] and all(z%12==0 for z in altered)
    print("Factor flow counts:",totals,". Physical beta residues modulo 24:",residues,altered)


if __name__ == '__main__':
    check()
