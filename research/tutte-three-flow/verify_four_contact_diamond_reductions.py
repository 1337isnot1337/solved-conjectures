"""Replay physical diamond flows, four-contact routing and the all-ear rank test."""

from itertools import permutations, product
from random import Random


def physical_words():
    # Vertices 0,1 are spines (incoming); 2,3 are ears (outgoing).
    edges = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3)]
    words = set()
    for signs in product((-1, 1), repeat=5):
        div = [0] * 4
        for (u, v), a in zip(edges, signs):
            div[u] += a
            div[v] -= a
        words.add(tuple((s * t) % 3 for s, t in zip((-1, -1, 1, 1), div)))
    algebraic = {(x, y, u, v) for x, y, u, v in product(range(3), repeat=4)
                 if (x+y-u-v) % 3 == 0 and (x != y or u == 0 or v == 0)}
    assert words == algebraic and len(words) == 23
    return words


def components(nodes, edges):
    sets = [{v} for v in nodes]
    for a, b in edges:
        left = next(c for c in sets if a in c)
        right = next(c for c in sets if b in c)
        if left is not right:
            left.update(right)
            sets.remove(right)
    return sets


def network_test(n, p, permitted):
    # Slots 0,1 supply the two inputs.  Destinations 2n,2n+1 are the outputs.
    if max(p[:2]) >= 2 * n:
        return False
    internal = [(i, j) for i, j in enumerate(p) if i >= 2 and j < 2 * n]
    if len(components(range(n), [((i-2)//2, j//2) for i, j in internal])) != 1:
        return False
    inputs_at = [p.index(j) for j in range(2 * n)]
    found = set()
    for values in product(range(3), repeat=2*n+2):
        if all((values[inputs_at[2*z]], values[inputs_at[2*z+1]],
                values[2+2*z], values[3+2*z]) in permitted for z in range(n)):
            found.add((values[0], values[1], values[p.index(2*n)], values[p.index(2*n+1)]))
    assert permitted <= found
    return True


def check_four_contacts():
    permitted = physical_words()
    count = 0
    for n in (1, 2):
        for p in permutations(range(2*n+2)):
            count += network_test(n, p, permitted)
    rng = Random(375)
    third = 0
    for _ in range(180):
        p = list(range(8))
        rng.shuffle(p)
        if network_test(3, p, permitted):
            third += 1
            if third == 24:
                break
    assert third == 24
    return count, third


def rank_test():
    rng = Random(1237)
    examined = special = 0
    for nd in range(6):
        nb = nd + 4
        tails = [i for i in range(nb) for _ in range(3 if i < 4 else 2)]
        heads = [i for i in range(4, nb+6) for _ in range(2)]
        found = 0
        for _ in range(160):
            rng.shuffle(heads)
            edges = list(zip(tails, heads))
            if len(components(range(nb+6), edges)) != 1:
                continue
            for mask in range(1 << nb):
                chosen = {i for i in range(nb) if mask >> i & 1}
                after = components(range(nb+6), [(u,v) for u,v in edges if u not in chosen])
                rank = sum(u in chosen for u,_ in edges) + 1 - len(after)
                assert rank >= len(chosen) - 1
                if rank == len(chosen)-1 and chosen and min(chosen) >= 4:
                    for part in after:
                        s = len(part & set(range(4)))
                        l = len(part & (chosen | set(range(nb,nb+6))))
                        assert (s,l) in {(0,1),(1,2),(2,3)}
                        assert sum(u in chosen and v in part for u,v in edges) == 2-s
                    special += 1
                examined += 1
            found += 1
            if found == 12:
                break
        assert found == 12
    # Three components after removing both outgoing arcs of diamond 4.
    # Their source/sink counts are (2,3), (1,2), and (1,2), respectively.
    nb = 7
    edges = [(u,v) for u in (0,1) for v in (4,7,8)]
    for source, diamond, left, right in ((2,5,9,10),(3,6,11,12)):
        edges.extend([(source,diamond),(source,left),(source,right),
                      (4,diamond),(diamond,left),(diamond,right)])
    after = components(range(nb+6), [(u,v) for u,v in edges if u != 4])
    assert len(components(range(nb+6), edges)) == 1 and len(after) == 3
    assert 2 + 1 - len(after) == 0
    for part in after:
        sources = len(part & set(range(4)))
        slots = len(part & ({4} | set(range(nb,nb+6))))
        assert (sources, slots) in {(1,2), (2,3)}
        assert sum(u == 4 and v in part for u,v in edges) == 2-sources
    return examined + 1, special + 1


if __name__ == '__main__':
    small, third = check_four_contacts()
    partitions, equalities = rank_test()
    print(f'{small} labelled one-/two-diamond networks and {third} three-diamond networks contain all 23 physical cap rows.')
    print(f'{partitions} cographic rank checks, including {equalities} exact all-diamond deficiency fixture.')
