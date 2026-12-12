"""Exact boundary responses of strongly connected, vertex-unlinked diamond regions."""

from itertools import combinations, permutations, product
from random import Random

from verify_diamond_network_smoothing import physical_gate


def extreme_separator(t, left, right, extra_feedback=False):
    """Two full binary trees meet at (t+1)/2 independent double sites."""
    middle = (t + 1) // 2
    sink = t + middle
    n = sink + t
    wires = {}

    def connect(a, b):
        assert a not in wires and b not in wires.values()
        wires[a] = b

    leaves = []
    for i in range(t):
        for side in range(2):
            child = 2*i + side + 1
            if child < t:
                connect(2*i + side, 2*child)
                connect(2*(sink + t-1-child), 2*(sink + t-1-i) + side)
            else:
                leaves.append((2*i + side, 2*(sink + t-1-i) + side))
    for j, leaf in enumerate(left):
        connect(leaves[leaf][0], 2*t+j)
    for j, leaf in enumerate(right):
        connect(2*t+j, leaves[leaf][1])
    connect(2*(n-1), 0)
    if extra_feedback:
        connect(2*(n-1)+1, 3)
    return n, wires


def reachable(start, arcs, removed=frozenset()):
    reached = set(start) - removed
    fringe = list(reached)
    while fringe:
        at = fringe.pop()
        for new in arcs[at] - removed - reached:
            reached.add(new)
            fringe.append(new)
    return reached


def verify_separator(n, wires):
    ins = sorted(set(range(2*n)) - set(wires.values()))
    outs = sorted(set(range(2*n)) - set(wires))
    source = {i//2 for i in ins}
    sink = {i//2 for i in outs}
    assert len(source) == len(sink) == len(ins)
    edges = [(a//2, b//2) for a, b in wires.items()]
    arcs = [set() for _ in range(n)]
    for a, b in edges:
        arcs[a].add(b)
    assert sum(map(len, arcs)) == len(edges)
    for v in range(n):
        assert len(reachable({v}, arcs)) == n
        assert v not in arcs[v]
        assert all(v not in arcs[w] for w in arcs[v])
        assert all(v not in arcs[z] for w in arcs[v] for z in arcs[w])
    for k in range(1, len(ins)):
        count = 0
        for chosen in combinations(range(n), k):
            cut = set(chosen)
            before = reachable(source, arcs, cut)
            if before & sink:
                continue
            after = set(range(n)) - cut - before
            blocks = [(cut, cut), (after, cut), (cut, before), (after, before)]
            charges = [sum(a in x and b in y for a, b in edges) for x, y in blocks]
            assert sum(charges) == 2*k - len(ins)
            if sum(charges) == 1:
                assert charges == [0, 0, 0, 1]
            count += 1
        if count:
            assert k == (len(ins)+2)//2
            return k, count
    raise AssertionError("The fixture unexpectedly has a vertex-disjoint full routing")


def exact_table(n, wires, rows):
    # Cut backward wires in the supplied order. Each transfer carries bitsets of
    # all starting words, including the temporary feedback coordinates.
    incoming = sorted(set(range(2*n)) - set(wires.values()))
    outgoing = sorted(set(range(2*n)) - set(wires))
    feedback = sorted((a,b) for a,b in wires.items() if a//2 >= b//2)
    t, f = len(incoming), len(feedback)
    assert len(outgoing) == t
    width = t+f
    states = list(product(range(3), repeat=width))
    index = {x: i for i, x in enumerate(states)}
    open_slots = incoming + [b for _,b in feedback]
    open_tag = {a: -1-a for a,_ in feedback}
    masks = [1 << i for i in range(len(states))]
    transfers = {}
    for a, b, c, d in rows:
        transfers.setdefault((a,b), []).append((c,d))

    for j in range(n):
        i0, i1 = open_slots.index(2*j), open_slots.index(2*j+1)
        nxt = [0]*len(states)
        for x, word_mask in zip(states, masks):
            if not word_mask:
                continue
            y = list(x)
            for c, d in transfers[x[i0], x[i1]]:
                y[i0], y[i1] = c,d
                nxt[index[tuple(y)]] |= word_mask
        masks = nxt
        for slot, wire in [(i0,2*j), (i1,2*j+1)]:
            open_slots[slot] = open_tag.get(wire, wires.get(wire, -1-wire))

    positions = [open_slots.index(-1-a) for a in outgoing+[a for a,_ in feedback]]
    actual = list(product(range(3), repeat=t))
    actual_index = {x:i for i,x in enumerate(actual)}
    table = [0]*len(actual)
    for x, mask in zip(states, masks):
        out = tuple(x[p] for p in positions)
        feedback_word = out[t:]
        end = actual_index[out[:t]]
        for i, start in enumerate(actual):
            if mask & (1 << index[start+feedback_word]):
                table[i] |= 1 << end
    return actual, table


def prove_expansion(words, rows):
    # In each balanced fiber a perfect matching lets us identify source and
    # target states. Strict expansion is equivalent to strong connectivity of
    # the resulting digraph: every row contains its matched diagonal edge.
    nwords = len(words)
    networks = fibers = 0
    for s in range(3):
        bank = [i for i,x in enumerate(words) if sum(x)%3 == s]
        assert all(not (rows[i] >> j & 1) for i in bank for j in range(nwords)
                   if sum(words[j])%3 != s)
        partners = {}

        def augment(i, seen):
            for j in bank:
                if j in seen or not rows[i] >> j & 1:
                    continue
                seen.add(j)
                if j not in partners or augment(partners[j], seen):
                    partners[j] = i
                    return True
            return False

        for i in bank:
            assert augment(i, set())
        graph = {i:{partners[j] for j in bank if rows[i] >> j & 1} for i in bank}
        assert all(i in graph[i] for i in bank)
        assert reachable({bank[0]}, graph) == set(bank)
        transposed = {i:{j for j in bank if i in graph[j]} for i in bank}
        assert reachable({bank[0]}, transposed) == set(bank)
        if len(bank) <= 9:
            for subset in range(1, (1<<len(bank))-1):
                image = 0
                for k,i in enumerate(bank):
                    if subset >> k & 1:
                        image |= rows[i]
                assert image.bit_count() > subset.bit_count()
                networks += 1
        fibers += 1
    return fibers, networks


def check_cycle_packing(rows):
    # Two disjoint four-cycles. The second fixture subdivides a cross arc
    # with an additional diamond whose exposed exit lies on neither cycle.
    checks = 0
    root_cases = set()
    for subdivide in (False, True):
        n = 8 + int(subdivide)
        vertex = lambda v: v + int(subdivide and v >= 4)
        rings = [tuple(vertex(j) for j in range(i, 8, 2)) for i in (0, 1)]
        wires = {2*v: 2*cycle[(j+1) % 4]
                 for cycle in rings for j, v in enumerate(cycle)}
        for a, b in [(0,1), (1,4), (2,3), (3,6), (4,5)]:
            tail, head = 2*vertex(a)+1, 2*vertex(b)+1
            if subdivide and a == 3:
                wires[tail] = 8
                wires[8] = head
            else:
                wires[tail] = head
        words, table = exact_table(n, wires, rows)
        owners = [a//2 for a in sorted(set(range(2*n))-set(wires))]
        universal = {out for j, out in enumerate(words)
                     if all(table[i] >> j & 1 for i, x in enumerate(words)
                            if (sum(x)-sum(out)) % 3 == 0)}
        sites = tuple(range(len(owners)))
        for count in range(3):
            for packing in combinations(rings, count):
                # A physical site can carry the exposed ears of two banks.
                for joint in [()] + list(combinations(sites, 2)):
                    groups = [(j,) for j in sites if j not in joint]
                    if joint:
                        groups.append(joint)
                    neighbors = [{i for i, cycle in enumerate(packing)
                                  if any(owners[j] in cycle for j in group)}
                                 for group in groups]
                    for demands in product(range(3), repeat=len(groups)):
                        live = tuple(i for i, val in enumerate(demands) if val)
                        hall = all(len(set().union(*(neighbors[i] for i in subset)))+1
                                   >= len(subset) for size in range(2, len(live)+1)
                                   for subset in combinations(live, size))
                        found = False
                        for slots in product(*(groups[i] for i in live)):
                            cycle_ids = [next((k for k, cycle in enumerate(packing)
                                               if owners[j] in cycle), None) for j in slots]
                            occupied = set(cycle_ids) - {None}
                            if len(live) - len(occupied) > 1:
                                continue
                            found = True
                            out = [0]*len(owners)
                            for i, j in zip(live, slots):
                                out[j] = demands[i]
                            assert tuple(out) in universal
                            checks += 1
                            if len(live) >= 3 and len(live) == len(occupied)+1:
                                root_cases.add('singleton' if None in cycle_ids else 'cycle')
                        assert found == hall
    assert root_cases == {'singleton', 'cycle'}
    return checks


def main():
    rows = physical_gate()
    named = list(product(range(3), repeat=2))
    for bits in range(512):
        old = {v for j,v in enumerate(named) if bits >> j & 1}
        new = {(c,d) for a,b,c,d in rows if (a,b) in old}
        assert len(old-new) <= len(new)-len(old)
    rng = Random(375)
    cases = [(3, [0,2,1,3], list(p), False) for p in permutations(range(4))
             if p[0]//2 != p[1]//2 and p[2]//2 != p[3]//2]
    def simple_leaves():
        while True:
            leaves = rng.sample(range(6), 6)
            if all(leaves[i]//2 != leaves[i+1]//2 for i in (0, 2, 4)):
                return leaves

    for _ in range(4):
        left = simple_leaves()
        right = simple_leaves()
        cases.append((5,left,right,False))
        cases.append((5,left,right,True))
    separators = boundary = fibers = subsets = 0
    for t,left,right,extra in cases:
        n, wires = extreme_separator(t,left,right,extra)
        _, count = verify_separator(n, wires)
        words, table = exact_table(n, wires, rows)
        f, s = prove_expansion(words,table)
        separators += count
        fibers += f
        subsets += s
        boundary += sum(x.bit_count() for x in table)
    print(f'{len(cases)} unlinked strong networks; {separators} minimum separators')
    print(f'{boundary} realizable boundary pairs; {fibers} strictly expanding fibers')
    print(f'{subsets} proper subsets and all 512 local loss inequalities checked')
    print(f'{check_cycle_packing(rows)} cycle-packing assignments verified against every balanced input')


if __name__ == '__main__':
    main()
