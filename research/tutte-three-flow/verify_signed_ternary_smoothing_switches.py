"""Compare signed ternary star assignments, box pivots and weighted cubic repairs."""

from functools import reduce
from itertools import combinations, product
from operator import xor

from verify_fifteen_cell_colouring_parity import extend, reduce_column, separating_alternates, star_lists
from verify_prescribed_quintic_smoothing import geometry


def encode(indices):
    return reduce(xor, (1 << i for i in indices), 0)


def odd_box(pairs, target, columns):
    basis = {}
    residual = target
    for first, second in pairs:
        residual ^= columns[first]
        bigger = extend(basis, columns[first] ^ columns[second])
        if bigger is None:
            return False
        basis = bigger
    return reduce_column(residual, basis) == 0


def physical_trails(edges, pairs, stars):
    through = [{a: b, b: a} for a, b in pairs]
    seen = set()
    trails = []
    for start, inc in enumerate(stars):
        for first in inc:
            if first in seen or first in through[start]:
                continue
            v, edge, path = start, first, []
            while True:
                assert edge not in seen
                seen.add(edge)
                path.append(edge)
                u, w = edges[edge]
                v = w if v == u else u
                if edge not in through[v]:
                    break
                edge = through[v][edge]
            trails.append((start, v, path))
    return trails, len(seen) == len(edges)


def check_switches(edges, stars, pins, sign_targets, mandatory):
    count = len(edges)
    cut_basis = {}
    for v, star in enumerate(stars):
        if v not in pins:
            bigger = extend(cut_basis, encode(star))
            if bigger is not None:
                cut_basis = bigger
    columns = [reduce_column(1 << i, cut_basis) for i in range(count)]
    full = (1 << count) - 1
    pivots = 0
    for defect, witness in sign_targets.items():
        target = reduce_column(full ^ defect, cut_basis)
        if reduce_column(encode(witness), cut_basis) != target:
            continue   # This witness lies outside the prescribed all-positive pin phases.
        partners = separating_alternates(witness, stars)
        pairs = list(zip(witness, partners))
        assert odd_box(pairs, target, columns)
        for v, arm in enumerate(mandatory):
            a, b = pairs[v]
            if arm in (a, b):
                continue
            choices = []
            for kept in (a, b):
                pairs[v] = (arm, kept)
                if odd_box(pairs, target, columns):
                    choices.append(kept)
            assert len(choices) == 1
            pairs[v] = (arm, choices[0])
            pivots += 1
        arms, mates = zip(*pairs)
        parts, closed, _ = geometry(edges, arms, dict(enumerate(mates)))
        assert closed == 0 and parts <= len(pins)
        trails, no_circles = physical_trails(edges, pairs, stars)
        assert no_circles
        colours = []
        for colouring in range(1 << len(stars)):
            if any((colouring >> v) & 1 for v in pins):
                continue
            if all((((colouring >> u) ^ (colouring >> v) ^ (defect & encode(path)).bit_count()) & 1) == 1
                   for u, v, path in trails):
                colours.append(colouring)
        assert len(colours) == 1
    return pivots


def replay(edges, n):
    stars = star_lists(edges, n)
    full = (1 << len(edges)) - 1
    support = {}
    for colour in range(1 << (n - 1)):
        cut = encode(i for i, (u, v) in enumerate(edges) if ((colour >> u) ^ (colour >> v)) & 1)
        minimum = len(edges)
        for profile in product(*stars):
            defect = full ^ encode(profile) ^ cut
            support.setdefault(defect, profile)
            minimum = min(minimum, defect.bit_count())
        signs = [1 if (colour >> v) & 1 else -1 for v in range(n)]
        bound = 0
        for shore in range(1 << n):
            width = sum(((shore >> u) ^ (shore >> v)) & 1 for u, v in edges)
            sigma_x = sum(signs[v] for v in range(n) if (shore >> v) & 1)
            bound = max(bound, 3 * abs(2 * sigma_x - sum(signs)) // 2 - width)
        assert minimum == bound
    mandatory = [star[v % 5] for v, star in enumerate(stars)]
    phases = [{n - 1}, set(range(0, n, 2)), set(range(n))]
    flips = sum(check_switches(edges, stars, pins, support, mandatory) for pins in phases)
    costs = [1 + (e % 4) for e in range(len(edges))]
    if n == 4:
        costs[0] = 0
    prices = [sum(c for e, c in enumerate(costs) if (d >> e) & 1) for d in range(full + 1)]
    candidates = range(full + 1) if n == 2 else list(range(0, full + 1, 31)) + [full]
    optimum = {d: min(prices[d ^ attained] for attained in support) for d in candidates}
    observed = {d: sum(costs) for d in candidates}
    for mates in product(*[[e for e in star if e != arm] for star, arm in zip(stars, mandatory)]):
        if geometry(edges, mandatory, dict(enumerate(mates)))[:2] != (1, 0):
            continue
        trails, all_edges = physical_trails(edges, list(zip(mandatory, mates)), stars)
        assert all_edges
        for d in candidates:
            signed = [(u, v, (d & encode(path)).bit_count() & 1, min(costs[e] for e in path))
                      for u, v, path in trails]
            for colour in range(1 << (n - 1)):
                price = sum(w for u, v, h, w in signed if not (((colour >> u) ^ (colour >> v) ^ h) & 1))
                observed[d] = min(observed[d], price)
    assert optimum == observed
    assert flips > 0
    if n == 2:
        assert any(optimum.values())
    print(f'{n} sites: {len(support)} native signed edge sets, {flips} arm changes, '
          f'{len(candidates)} weighted optima and {1 << (n - 1)} majority-sign bounds.')


if __name__ == '__main__':
    replay([(0, 1)] * 5, 2)
    replay(list(combinations(range(4), 2)) + [(0, 1), (1, 2), (2, 3), (0, 3)], 4)
