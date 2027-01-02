"""Verify pairwise selection and the two repairs on physical quintic graphs."""

from collections import Counter
from itertools import combinations, product

from verify_unique_wide_residual_cuts import rank_two, rank_zero


def set_partitions(n):
    if n == 0:
        yield ()
        return
    label = 1 << (n - 1)
    for blocks in set_partitions(n - 1):
        yield blocks + (label,)
        for i, block in enumerate(blocks):
            yield blocks[:i] + (block | label,) + blocks[i + 1:]


def partition_state(blocks, pairs, triples):
    parallel = sum(1 << i for i, pair in enumerate(pairs)
                   if any(pair & block == pair for block in blocks))
    independent = sum(1 << i for i, triple in enumerate(triples)
                      if sum(bool(triple & block) for block in blocks) == 3)
    return blocks, parallel, independent


def bit_indices(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def check_families(n):
    labels = range(n)
    ground = (1 << n) - 1
    pairs = [sum(1 << j for j in pair) for pair in combinations(labels, 2)]
    triples = [sum(1 << j for j in triple) for triple in combinations(labels, 3)]
    states = [partition_state(blocks, pairs, triples)
              for blocks in set_partitions(n) if len(blocks) >= 3]
    incompatible = []
    for blocks, _, triples_mask in states:
        row = 0
        for i, (other, _, other_triples) in enumerate(states):
            failed = triples_mask & other_triples == 0
            assert failed == any(p | q == ground for p in blocks for q in other)
            if failed:
                row |= 1 << i
        incompatible.append(row)

    # Enumerate common neighborhoods. Enlarging either side of an incompatible
    # rectangle to its full neighborhood preserves any already separated pairs.
    all_states = (1 << len(states)) - 1
    neighborhoods = {all_states}
    for row in incompatible:
        neighborhoods |= {old & row for old in neighborhoods}
    rectangles = 0
    for right in neighborhoods - {0}:
        left = sum(1 << i for i, row in enumerate(incompatible) if row & right == right)
        if not left:
            continue
        rectangles += 1
        universal_pairs = []
        for side in (left, right):
            blocked = (1 << len(pairs)) - 1
            for i in bit_indices(side):
                blocked &= states[i][1]
            universal_pairs.append(blocked)
        assert any(universal_pairs)
    return len(states) ** 2, rectangles


def determinant(a, b, c):
    return sum(a[i] * (b[(i + 1) % 3] * c[(i + 2) % 3]
                       - b[(i + 2) % 3] * c[(i + 1) % 3]) for i in range(3))


def check_vector_matroids():
    # The first three points are distinct and collinear in the projective plane.
    columns = [(1, 0, 0), (0, 1, 0), (1, 1, 0), (0, 0, 1), (1, 0, 1)]
    profiles = set()
    for word in product(range(len(columns)), repeat=5):
        triples = sum(1 << j for j, (a, b, c) in enumerate(combinations(word, 3))
                      if determinant(columns[a], columns[b], columns[c]) % 3)
        if triples:
            blocks = tuple(sorted(sum(1 << i for i, v in enumerate(word) if v == x)
                                  for x in set(word)))
            profiles.add((blocks, triples))
    assert len(profiles) > len({blocks for blocks, _ in profiles})
    for blocks, triples in profiles:
        for other, other_triples in profiles:
            assert (triples & other_triples == 0) == any(
                p | q == 31 for p in blocks for q in other)
    return len(profiles) ** 2


def check_sink_linkages():
    vertices = range(4)
    possible_arcs = [(u, v) for u in vertices for v in vertices if u != v]
    count = 0
    for graph in range(1 << len(possible_arcs)):
        successors = [[] for _ in vertices]
        for index in bit_indices(graph):
            u, v = possible_arcs[index]
            successors[u].append((v, 1 << index))
        paths = {}
        for u in vertices:
            for v in vertices:
                def path_masks(here, seen, used):
                    if here == v:
                        yield used
                    else:
                        for nxt, bit in successors[here]:
                            if nxt not in seen:
                                yield from path_masks(nxt, seen | {nxt}, used | bit)

                paths[u, v] = tuple(path_masks(u, {u}, 0))
        if not all(paths.values()):
            continue
        for target, second in product(vertices, repeat=2):
            incoming = paths[second, target]
            if target != second and not any(a & b == 0 for a, b in combinations(incoming, 2)):
                continue
            for third in vertices:
                # The first token arrives directly at the target. Independently
                # select native routes of disjoint support for the other tokens.
                assert any(a & b == 0 for a in incoming for b in paths[third, target])
                count += 1
    return count


def check_reversal(arcs, roots, paths):
    starts = Counter(path[0] for path in paths)
    double, single = sorted(roots, key=starts.get, reverse=True)
    assert starts == {double: 2, single: 1}
    assert len({path[-1] for path in paths}) == 1
    reversed_arcs = set()
    for path in paths:
        assert len(set(path)) == len(path)
        assert set(roots).isdisjoint(path[1:])
        for arc in zip(path, path[1:]):
            assert arc not in reversed_arcs
            reversed_arcs.add(arc)
    original = set(arcs)
    assert len(arcs) == len(original) and reversed_arcs <= original
    repaired = (original - reversed_arcs) | {(b, a) for a, b in reversed_arcs}
    repaired.add((double, single))
    assert len(repaired) == len(arcs) + 1
    outdegree = Counter(u for u, _ in repaired)
    indegree = Counter(v for _, v in repaired)
    assert outdegree.keys() == indegree.keys()
    assert all(outdegree[v] + indegree[v] == 5 and outdegree[v] in {1, 4}
               for v in outdegree)


def check_physical_families():
    for n in (10, 16, 42):
        arcs, roots = rank_two(n)
        u, v = roots
        sink_path = [(c, i) for i in range(1, 6) for c in ('E', 'O')]
        paths = [[u, ('O', 5)], [u, ('A', 1)] + sink_path,
                 [v] + [('B', i) for i in range(1, 6)] + [('O', 5)]]
        check_reversal(arcs, roots, paths)
    for n in (6, 9):
        arcs, roots = rank_zero(n)
        u, v = roots
        target = (2, 'even', 4)
        paths = [[u, (0, 'left', 0), (0, 'mid', 4), target],
                 [u, (0, 'left', 1), (0, 'mid', 6), target],
                 [v, (1, 'left', 0), (1, 'mid', 4), (2, 'odd', 3), target]]
        check_reversal(arcs, roots, paths)


if __name__ == '__main__':
    counts = [check_families(n) for n in range(3, 7)]
    vectors = check_vector_matroids()
    sink_tests = check_sink_linkages()
    check_physical_families()
    print(f'{sum(x for x, _ in counts):,} ordered partition-matroid pairs, '
          f'{sum(y for _, y in counts):,} maximal incompatible family rectangles, '
          f'{vectors:,} ordered ternary matroid pairs, {sink_tests:,} sink linkages, '
          'and five physical quintic repairs passed.')
