"""Replay the two mixed circuit tests and the sharp pair bound on physical edges."""

from collections import Counter
from itertools import combinations, product

from verify_four_compatible_sections import check_conservation
from verify_unshifted_zero_supports import oriented_circuits, subsets


def check_mixed_supports(n, step):
    circles = [list(range(n)), [n + step*j % n for j in range(n)]]
    factor_pairs = [(u, circle[(j+1) % n]) for circle in circles
                    for j, u in enumerate(circle)]
    all_pairs = factor_pairs + [(i, i+n) for i in range(n)]
    edges = {1 << i: ends for i, ends in enumerate(all_pairs)}
    incident = [0]*(2*n)
    for edge, (u, v) in edges.items():
        incident[u] |= edge
        incident[v] |= edge
    rings = [(1 << n) - 1, ((1 << n) - 1) << n]
    factor = rings[0] | rings[1]
    matching = sum(edges) ^ factor
    even = [s for s in subsets(sum(edges))
            if all((s & star).bit_count() % 2 == 0 for star in incident)]
    # Direct Klein-flow zero sets, with the first coordinate fixed.
    klein = {w: {sum(edges) & ~(w | other) for other in even
                 if (w | other) & matching == matching} for w in even}
    centers = {}
    for marks in subsets(matching):
        initial = 0
        for r, circle in enumerate(circles):
            sign = 0
            for j, v in enumerate(circle):
                sign ^= int(not (marks & incident[v]))
                initial |= sign << (r*n+j)
            if sign:
                break
        else:
            centers[marks] = [initial ^ phase for phase in (0, *rings, factor)]

    totals = Counter()
    allzeros = set.union(*klein.values())
    for protected in (0, *rings, factor):
        # A uniform target can be either sign independently on each other ring.
        uniforms = [r for r in rings if not r & protected]
        seen = set()
        for z in even:
            w = z ^ protected
            tested = factor & ~w
            multiplicity = 1 << len(oriented_circuits(w, edges, incident))
            for orientations in product(*oriented_circuits(z, edges, incident)):
                positive = sum(orientations)
                for signs in product((0, 1), repeat=len(uniforms)):
                    target = (positive & protected) | sum(r for r, s in zip(uniforms, signs) if s)
                    defects = Counter((phase ^ target) & tested
                                      for marks in subsets(z & matching)
                                      for phase in centers.get(marks, ()))
                    assert set(defects) == klein[w]
                    assert all(v == multiplicity for v in defects.values())
                    totals['targets'] += 1
                    totals['physical realizations'] += sum(defects.values())
                    seen.update(defects)
        assert seen == allzeros
    return totals


def check_column_types():
    # The bad column is constant. Independently put the rare entry in any
    # position and put the two ones of the balanced column on any pair.
    labels = tuple(range(4))
    count = 0
    for ones in combinations(labels, 2):
        for rare1, rare4 in product(labels, repeat=2):
            by_edge = [(0, 0, 0, 0), tuple(1 if i in ones else 4 for i in labels),
                       tuple(1 if i == rare1 else 3 for i in labels),
                       tuple(4 if i == rare4 else 2 for i in labels)]
            for triple in combinations(labels, 3):
                assert {col[i] for i in triple for col in by_edge} == set(range(5))
            for pair in combinations(labels, 2):
                if len({col[i] for i in pair for col in by_edge}) < 5:
                    assert (pair[0] in ones) == (pair[1] in ones)
            count += 1
    return count


def check_sharpness():
    n = 5
    order = (0, 2, 4, 1, 3)
    g = (0,0,0,0,-1, 0,0,1,1,1, -1,0,0,0,1)
    centers = (2,3,2,3,2)*2
    rows = [
        (3,2,1,2,1, 1,2,3,4,3, -2,1,1,-1,1),
        (1,2,3,2,1, 3,2,3,2,3, 0,-1,-1,1,1),
        (3,4,3,2,3, 3,4,3,2,3, 0,-1,1,1,-1),
        (3,2,3,4,3, 3,2,3,4,3, 0,1,-1,-1,1),
    ]
    for row in [g, *rows]:
        check_conservation(row, n, lower_order=order)
    for e, col in enumerate(zip(*rows)):
        assert sum(col) == 2*g[e] + (10 if e < 10 else 0)
        if e < 10:
            assert all(abs(x-centers[e]) == 1 for x in col)
        elif e == 10:
            assert sorted(col) == [-2, 0, 0, 0]
        else:
            assert all(abs(x) == 1 for x in col)
    h = [[(x+2*z) % 5 for x, z in zip(row, g)] for row in rows]
    good = {}
    for size in (2, 3):
        for group in combinations(range(4), size):
            missed = [set(range(5)) - {h[i][e] for i in group for e in range(start, start+n)}
                      for start in (0, n)]
            if size == 3:
                assert not missed[1]
            if all(missed):
                good[group] = missed
                a, b = (min(values) for values in missed)
                for i in group:
                    flow = [(x-(a if e < n else b if e < 2*n else 0)) % 5
                            for e, x in enumerate(h[i])]
                    assert all(flow)
                    check_conservation(flow, n, 5, lower_order=order)
    assert good == {(0, 3): [{0}, {4}], (1, 2): [{0}, {1}]}


if __name__ == '__main__':
    for name, n, step in [('triangular prism', 3, 1), ('cube', 4, 1), ('Petersen', 5, 2)]:
        print(name, dict(check_mixed_supports(n, step)))
    print(check_column_types(), 'independent quartet labelings exclude every triple')
    check_sharpness()
    print('Petersen: two disjoint pairs simultaneously repaired in their respective shifts')
