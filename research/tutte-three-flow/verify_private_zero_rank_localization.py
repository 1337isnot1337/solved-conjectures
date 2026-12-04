"""Check the rank localization, simultaneous physical splits and sharp component count."""

from itertools import combinations, product

from verify_nonlinear_puncture_superposition import divergence
from verify_paired_puncture_flows import flows
from verify_physical_minority_switches import linear_basis, minority, possible_sums, reduce_vector


def edge_stars(n, edges):
    return [[i for i, endpoints in enumerate(edges) if v in endpoints] for v in range(n)]


def choices_and_cut(n, edges, lists, bases):
    cut = linear_basis(sum(1 << i for i in star) for star in edge_stars(n, edges))
    return [[reduce_vector((1 << j) ^ (1 << i), cut) for i in options]
            for j, options in zip(bases, lists)], cut


def components(vertices, edges):
    vertices = set(vertices)
    groups = []
    while vertices:
        reached = {next(iter(vertices))}
        queue = list(reached)
        while queue:
            v = queue.pop()
            for a, b in edges:
                w = b if a == v else a if b == v else None
                if w in vertices and w not in reached:
                    reached.add(w)
                    queue.append(w)
        vertices -= reached
        groups.append(reached)
    return groups


def witness_lists(n, edges, privates):
    stars = edge_stars(n, edges)
    lists = [set() for _ in stars]
    for hole, row in privates:
        assert row.count(0) == 1 and row[hole] == 0 and not any(divergence(n, edges, row))
        restored = list(row)
        restored[hole] = 1 if hole % 2 == 0 else 2
        for v, star in enumerate(stars):
            outward = [i for i in star if ((edges[i][0] == v) == (restored[i] == 1))]
            odd = outward if len(outward) % 2 else set(star).difference(outward)
            assert len(odd) == (3 if v in edges[hole] else 1)
            lists[v].update(odd)
    return [sorted(options) for options in lists]


def obstructed_core():
    # Two edges to a 2-pole add one incidence of each sign to each K4 vertex.
    edges = list(combinations(range(4), 2))
    core = tuple(edges)
    for v in range(4):
        a, b = 4 + 2*v, 5 + 2*v
        edges += [(v, a), (a, b), (a, b), (a, b), (a, b), (b, v)]
    edges = tuple(edges)
    k4 = flows(4, core)
    assert not any(0 not in row for row, _ in k4)
    privates = []
    for h in range(6):
        row = next(row for row, _ in k4 if row.count(0) == 1 and not row[h])
        privates.append((h, row + (1,) * 24))
    lists = witness_lists(12, edges, privates)
    assert all(len(x) == 1 for x in lists[4:])
    protected_tests = 0
    for bases in ([x[0] for x in lists], [x[-1] for x in lists]):
        choices, cut = choices_and_cut(12, edges, lists, bases)
        for mask in range(1, 16):
            indices = [v for v in range(4) if mask >> v & 1]
            vectors = [x for v in indices for x in choices[v]]
            rank = len(linear_basis(vectors))
            assert rank >= len(indices) + 1
            assert len(possible_sums([choices[v] for v in indices])) < 1 << rank
        for h in range(len(edges)):
            column = reduce_vector(1 << h, cut)
            assert column
            for partners in product(*(x for x in lists[:4])):
                selected = [reduce_vector((1 << bases[v]) ^ (1 << partners[v]), cut)
                            for v in range(4)]
                if len(linear_basis([column, *selected])) != 5:
                    continue
                split_edges = []
                for i, edge in enumerate(edges):
                    if i != h:
                        split_edges.append(tuple(12+v if v < 4 and i in (bases[v], partners[v])
                                                 else v for v in edge))
                assert len(components(range(16), split_edges)) == 1
                protected_tests += 1
                break
            else:
                raise AssertionError('No simultaneous splitting preserving the chosen edge')
    print('Bridgeless quintic K4 construction: 6 private witnesses, 30 rank checks,',
          protected_tests, 'physical protected-edge splittings.')


def positive_repair():
    edges = ((0, 1),) * 5
    family = flows(2, edges)
    row = next(row for row, _ in family if row.count(0) == 1 and row[0] == 0)
    lists = witness_lists(2, edges, [(0, row)])
    choices, cut = choices_and_cut(2, edges, lists, [x[0] for x in lists])
    assert lists[0] == lists[1] and len(lists[0]) == 3
    assert len(possible_sums(choices)) == 1 << len(linear_basis(choices[0]+choices[1]))
    target = reduce_vector(31, cut)
    assert target in possible_sums(choices)
    # Directly impose the actual singleton choices obtained by replacement.
    successes = 0
    for values, _ in family:
        if 0 in values:
            continue
        chosen = values.index(1 if values.count(1) == 1 else 2)
        successes += chosen in lists[0]
    assert successes == 2 * possible_sums(choices)[target] == 6
    print('Five parallel edges: a saturated two-vertex set reconstructs 6 full flows.')


def sharp_component_cut():
    edges = [(0, 1)] * 3
    baseline = [1] * 3
    zeros = set()
    for j in range(4):
        root, a, b = 2+3*j, 3+3*j, 4+3*j
        zeros.add(len(edges))
        edges += [(j//2, root), (root, a), (root, a), (root, b), (root, b)] + [(a, b)] * 3
        baseline += [0, 1, 2, 1, 2, 1, 1, 1]
    stars = edge_stars(14, edges)
    assert all(len(star) == 5 for star in stars) and not any(divergence(14, edges, baseline))
    incident = {v for i in zeros for v in edges[i]}
    lists = [star if v in incident else [minority(star, baseline, edges, v)]
             for v, star in enumerate(stars)]
    choices, _ = choices_and_cut(14, edges, lists, [x[0] for x in lists])
    assert len(possible_sums([choices[0]])) == 1 << len(linear_basis(choices[0])) == 4
    outside = components(range(1, 14), edges)
    widths = [sum(0 in edges[i] and any(v in group for v in edges[i]) for i in zeros)
              for group in outside]
    assert sorted(widths) == [0, 1, 1]
    print('Four restored bridges: saturated central site and component crossing counts 0,1,1.')


if __name__ == '__main__':
    obstructed_core()
    positive_repair()
    sharp_component_cut()
