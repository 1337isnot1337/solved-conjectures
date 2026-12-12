"""Verify quintic minority lists and their cycle-space reduction on physical flows."""

from collections import Counter
from itertools import combinations, product
from functools import reduce
from math import prod
from operator import xor

from verify_nonlinear_puncture_superposition import MARKED, ORDINARY, divergence
from verify_paired_puncture_flows import flows


def reduce_vector(x, basis):
    for b in basis:
        if b ^ x < x:
            x ^= b
    return x


def linear_basis(vectors):
    basis = []
    for x in vectors:
        x = reduce_vector(x, basis)
        if x:
            basis.append(x)
            basis.sort(reverse=True)
    return basis


def possible_sums(options):
    counts = Counter({0: 1})
    for choices in options:
        extended = Counter()
        for old, count in counts.items():
            for x in choices:
                extended[old ^ x] += count
        counts = extended
    return counts


def minority(star, row, edges, v):
    outward = [row[i] if edges[i][0] == v else -row[i] % 3 for i in star]
    assert not any(x == 0 for x in outward)
    return star[outward.index(1 if outward.count(1) == 1 else 2)]


def check_triple(n, edges, witnesses, full_rows, strict=False):
    m = len(edges)
    stars = [[i for i, pair in enumerate(edges) if v in pair] for v in range(n)]
    columns = tuple(zip(*witnesses))
    alpha = divergence(n, edges, [prod(col) % 3 for col in columns])
    layers = [[0] * m for _ in range(4)]
    marks = set()
    for i, col in enumerate(columns):
        if 0 in col:
            marks.add(i)
            for j in MARKED[col]:
                layers[j][i] = -1
        else:
            j, _ = ORDINARY[col]
            layers[j][i] = 1
    lists = []
    for v, star in enumerate(stars):
        totals = [sum(layer[i] for i in star) for layer in layers]
        choices = [i for i in star if all(bool((total + layer[i]) % 3) == bool(alpha[v])
                                          for total, layer in zip(totals, layers))]
        lists.append(choices)
        if not marks.intersection(star):
            old = {minority(star, row, edges, v) for row in witnesses}
            assert set(choices) == (set(star) if len(old) == 1 else old)

    direct = 0
    for row in full_rows:
        new_divs = [divergence(n, edges, [a*b for a, b in zip(layer, row)]) for layer in layers]
        valid = all(bool(d[v]) == bool(alpha[v]) for d in new_divs for v in range(n))
        assert valid == all(minority(star, row, edges, v) in lists[v]
                            for v, star in enumerate(stars))
        direct += valid
    if not all(lists):
        assert not direct
        return 'empty', 0

    cut = linear_basis(sum(1 << i for i in star) for star in stars)
    target = (1 << m) - 1
    options = []
    for choices in lists:
        first = choices[0]
        target ^= 1 << first
        options.append([reduce_vector((1 << first) ^ (1 << i), cut) for i in choices])
    target = reduce_vector(target, cut)
    assert 2 * possible_sums(options)[target] == direct
    spaces = {}
    for subset in range(1 << n):
        spaces[subset] = linear_basis(x for v in range(n) if subset >> v & 1 for x in options[v])
    entire = (1 << n) - 1
    if reduce_vector(target, spaces[entire]):
        # Exhaust the small physical Eulerian sets by imposing edge-choice equality first.
        equal_sets = {i: {i} for i in range(m)}
        for choices in lists:
            joined = set.union(*(equal_sets[i] for i in choices))
            for i in joined:
                equal_sets[i] = joined
        edge_classes = {tuple(sorted(s)) for s in equal_sets.values()}
        cuts = [sum(1 << i for i in star) for star in stars]
        for cycle in possible_sums([(0, sum(1 << i for i in group)) for group in edge_classes]):
            if all(not (cycle & c).bit_count() % 2 for c in cuts) and (cycle & target).bit_count() % 2:
                break
        else:
            raise AssertionError('Missing Eulerian parity witness')
        assert not direct
        return 'parity', 0

    chosen = min(spaces, key=lambda s: (len(spaces[s]) - s.bit_count(), -s.bit_count()))
    core_basis = spaces[chosen]
    sums = possible_sums([options[v] for v in range(n) if chosen >> v & 1])
    assert len(sums) == 1 << len(core_basis)
    outside = entire ^ chosen
    for subset in spaces:
        if subset and not (chosen & subset):
            assert len(spaces[chosen | subset]) - len(core_basis) > subset.bit_count()
    remaining = [[reduce_vector(x, core_basis) for x in options[v]]
                 for v in range(n) if outside >> v & 1]
    residual = possible_sums(remaining)
    assert bool(residual[reduce_vector(target, core_basis)]) == bool(direct)
    if strict:
        assert [len(choices) for choices in lists] == [2, 4, 2, 2, 3, 3]
        assert (outside.bit_count(), len(spaces[entire])-len(core_basis), direct) == (3, 6, 4)
        repairs = [tuple(x for x in row if x) for row in product(*options)
                   if reduce(xor, row, 0) == target]
        shortest = min(repairs, key=len)
        assert len(linear_basis(shortest)) == len(shortest)
        assert len(linear_basis((*shortest, target))) == len(shortest)
        for i in range(len(shortest)):
            assert reduce_vector(target, linear_basis(shortest[:i] + shortest[i+1:]))
        # Check the minimum number of switches independently from the produced physical signs.
        assert min(sum(i != choices[0] for i, choices in zip(selected, lists))
                   for selected in ([minority(star, row, edges, v) for v, star in enumerate(stars)]
                                    for row in full_rows)
                   if all(i in choices for i, choices in zip(selected, lists))) == len(shortest)
    return ('spanning' if not outside else 'residual'), direct


def test_graph(n, edges):
    family = flows(n, edges)
    full = [r for r, _ in family if 0 not in r]
    private = [next(r for r, _ in family if r.count(0) == 1 and r[i] == 0) for i in range(len(edges))]
    classes = Counter()
    successes = 0
    for witnesses in combinations(private, 3):
        group, count = check_triple(n, edges, witnesses, full)
        classes[group] += 1
        successes += count > 0
    print(n, 'vertices:', dict(sorted(classes.items())), 'successful triples:', successes)
    return full


if __name__ == '__main__':
    test_graph(2, ((0, 1),) * 5)
    edges = tuple(combinations(range(6), 2))
    full = test_graph(6, edges)
    words = ('012121212212212', '101221222121222', '122221012222221')
    check_triple(6, edges, tuple(tuple(map(int, s)) for s in words), full, strict=True)
    print('Strict K6 example: four physical flows, three residual sites, six residual dimensions.')
