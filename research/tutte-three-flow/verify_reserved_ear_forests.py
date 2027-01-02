"""Replay ear ranks on physical bank interfaces and face partitions on true dipoles."""

from itertools import combinations, combinations_with_replacement, product
from random import Random

from verify_four_contact_diamond_reductions import components
from verify_triangle_tree_boundary_paths import color_paths, triangle_trees


def face_tests():
    count = missed = 0
    for n in range(3, 7):
        for faces, edges, colors in triangle_trees(n):
            words = set()
            for signs in product((-1, 1), repeat=len(edges)):
                demand = [0] * n
                for (u, v), sign in zip(edges, signs):
                    demand[u] += sign
                    demand[v] -= sign
                words.add(tuple(x % 3 for x in demand))
            masks = color_paths(faces, colors)
            all_faces = (1 << len(faces)) - 1
            for k in (1, 2, 3):
                for pairs in combinations_with_replacement(combinations(range(n), 2), k):
                    union = 0
                    partition = True
                    for pair in pairs:
                        support = masks.get(pair, 0)
                        if not support or union & support:
                            partition = False
                        union |= support
                    partition = partition and union == all_faces
                    for signs in product((-1, 1), repeat=k):
                        demand = [0] * n
                        for (u,v), sign in zip(pairs, signs):
                            demand[u] += sign
                            demand[v] -= sign
                        if tuple(x % 3 for x in demand) in words:
                            break
                    else:
                        assert partition and len(faces) % 2 == 0
                        missed += 1
                        count += 1
                        continue
                    assert not partition
                    count += 1
    return count, missed


def bank_degrees():
    shapes = set()
    for n in range(3, 8):
        for _, edges, _ in triangle_trees(n):
            degrees = tuple(sorted(sum(v in e for e in edges) for v in range(n)))
            if max(degrees) <= 5:
                shapes.add(degrees)
    return sorted(shapes)


def rank_test(regions, rng):
    c = len(regions)
    ears = [i for i, bank in enumerate(regions) for degree in bank if degree == 2]
    other = [(i,degree) for i, bank in enumerate(regions) for degree in bank if degree > 2]
    rng.shuffle(ears)
    arcs = []
    nodes = c
    for i, degree in other:
        eligible = [j for j, b in enumerate(ears) if b != i]
        if degree == 3 and eligible and rng.randrange(5):
            arcs.append((ears.pop(rng.choice(eligible)), i))
        else:
            arcs.append((nodes, i))
            nodes += 1
    while ears:
        i = ears.pop()
        arcs.append((i, nodes))
        eligible = [j for j,b in enumerate(ears) if b != i]
        if eligible and rng.randrange(5):
            arcs.append((ears.pop(rng.choice(eligible)), nodes))
        nodes += 1
    h = len(arcs) - nodes + 1
    if h > c-1 or len(components(range(nodes), arcs)) != 1:
        return None
    n5 = sum(bank.count(5) for bank in regions)
    # Suppressing an ordinary ear-to-spine site preserves all cycles. If
    # just one of its banks is retained, the missing half is only a leaf.
    for mask in range(1, 1 << c):
        subset = {i for i in range(c) if mask >> i & 1}
        edges = [(u, v) for u, v in arcs if (u >= c or u in subset) and (v >= c or v in subset)]
        active = subset | {v for edge in edges for v in edge}
        cycles = len(edges) - len(active) + len(components(active, edges))
        if cycles >= len(subset):
            return None

    deficiency = 0
    for mask in range(1 << c):
        ordinary = [(u,v) for u,v in arcs if u >= c or not mask >> u & 1]
        pieces = components(range(nodes), ordinary)
        rank = len(arcs)-len(ordinary)+1-len(pieces)
        deficiency = max(deficiency, mask.bit_count()-rank)
        sinks = {v for v in range(c, nodes) if all(v != u for u, _ in arcs)}
        for piece in pieces:
            banks = [v for v in piece if v < c]
            chosen = [v for v in banks if mask >> v & 1]
            intact = [v for v in banks if v not in chosen]
            source_units = sum(regions[v].count(2)-2 for v in intact)
            m = len(piece & sinks) + len(chosen)
            loss = source_units - m + 1
            if loss > 0:
                assert sum(regions[v].count(5) for v in banks) >= 4*loss-2
    assert deficiency <= c-h+n5//2
    return h-(c-deficiency)


def main():
    faces, missed = face_tests()
    rng = Random(3759)
    shapes = bank_degrees()
    tested = loss = 0
    for _ in range(3200):
        row = rank_test(rng.choices(shapes, k=rng.randrange(2,8)), rng)
        if row is not None:
            tested += 1
            loss += row > 0
    assert tested >= 400
    print(f"{faces} native bank/dipole systems; {missed} universally failed signings with a face partition; "
          f"{tested} connected physical incidence networks checked; "
          f"{loss} had ear-representative rank strictly below their cycle rank")


if __name__ == "__main__":
    main()
