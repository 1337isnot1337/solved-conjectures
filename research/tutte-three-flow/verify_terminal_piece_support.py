"""Brute-force checks for support saturation and terminal cut preservation."""

from collections import Counter
from functools import cache
from itertools import combinations, product
from random import Random


class Space:
    def __init__(self, dimension):
        self.dimension = dimension
        self.points = tuple(product(range(3), repeat=dimension))
        index = {x: i for i, x in enumerate(self.points)}
        self.plus = [[index[tuple((a + b) % 3 for a, b in zip(x, y))]
                      for y in self.points] for x in self.points]
        self.negative = [index[tuple(-v % 3 for v in x)] for x in self.points]
        self.ranks = {3 ** j: j for j in range(dimension + 1)}

    def sumset(self, sets):
        total = {0}
        for values in sets:
            total = {self.plus[x][y] for x in total for y in values}
        return total

    @cache
    def span(self, generators):
        result = {0}
        for x in generators:
            if x not in result:
                result = self.sumset((result, {0, x, self.negative[x]}))
        return frozenset(result)


def reduction(space, factors, k, stats):
    if any(not a for a in factors):
        return {next(i for i, a in enumerate(factors) if not a)}, {0}
    origin = [min(a) for a in factors]
    normalized = [frozenset(space.plus[x][space.negative[b]] for x in a)
                  for a, b in zip(factors, origin)]
    available = set(range(len(factors)))
    retained = set()
    filled = frozenset({0})
    while True:
        available = {i for i in available if not normalized[i] <= filled}
        saturated = None
        for size in range(k, len(available) + 1):
            for family in combinations(sorted(available), size):
                joined = space.span(filled.union(*(normalized[i] for i in family)))
                gain = space.ranks[len(joined)] - space.ranks[len(filled)]
                if size >= k * gain:
                    assert size == k * gain
                    saturated = family, joined
                    break
            if saturated:
                break
        if not saturated:
            break
        family, filled = saturated
        retained.update(family)
        available.difference_update(family)
        assert space.sumset(normalized[i] for i in retained) == filled
        stats['saturation steps'] += 1
    assert not available or len(available) < k * (space.dimension - space.ranks[len(filled)])
    retained.update(available)
    omitted = sorted(set(range(len(factors))) - retained)
    target = space.sumset(normalized)
    kept = space.sumset(normalized[i] for i in retained)
    for offset in space.sumset(normalized[i] for i in omitted):
        assert {space.plus[x][offset] for x in kept} == target
    assert len(retained) <= k * space.dimension
    if all({space.negative[x] for x in a} == a for a in factors):
        assert space.sumset(factors[i] for i in retained) == space.sumset(factors)
    stats['frozen factors'] += len(omitted)
    return retained, filled


def physical_support(space, t, edges):
    vertices = sorted({v for edge in edges for v in edge} | set(range(t)))
    local_indices = {v: i for i, v in enumerate(vertices)}
    support = set()
    for signs in product((-1, 1), repeat=len(edges)):
        z = [0] * len(vertices)
        for (u, v), sign in zip(edges, signs):
            z[local_indices[u]] += sign
            z[local_indices[v]] -= sign
        if all(z[local_indices[v]] % 3 == 0 for v in vertices if v >= t):
            support.add(space.points.index(tuple(z[v] % 3 for v in range(t - 1))))
    return support


def cut_values(t, edges):
    vertices = sorted({v for edge in edges for v in edge} | set(range(t)))
    position = {v: i for i, v in enumerate(vertices)}
    values = [len(edges) + 1] * (1 << t)
    global_width = len(edges) + 1
    for mask in range(1, (1 << len(vertices)) - 1):
        width = sum(((mask >> position[u]) ^ (mask >> position[v])) & 1 for u, v in edges)
        index = mask & ((1 << t) - 1)
        values[index] = min(values[index], width)
        global_width = min(global_width, width)
    return values[1:-1], global_width


def cut_pieces(attachments, t, k):
    chosen = set()
    for _ in range(k):
        tags = list(range(t))
        for i, sites in enumerate(attachments):
            if i in chosen:
                continue
            touched = {tags[v] for v in sites}
            if len(touched) > 1:
                first = min(touched)
                tags = [first if x in touched else x for x in tags]
                chosen.add(i)
    return chosen


def physical_case(space, t, pieces, stats, graphic=False):
    subsets = [physical_support(space, t, p) for p in pieces]
    active, filled = reduction(space, subsets, 3 if graphic else 4, stats)
    edges = [e for piece in pieces for e in piece]
    full = space.sumset(subsets)
    if len(edges) <= 12:
        assert physical_support(space, t, edges) == full
        stats['direct orientation comparisons'] += 1
    attachments = [{v for edge in p for v in edge if v < t} for p in pieces]
    before, global_width = cut_values(t, edges)
    for k in range(1, 5):
        kept = active | cut_pieces(attachments, t, k)
        assert len(kept) <= (k + (3 if graphic else 4)) * (t - 1)
        assert space.sumset(subsets[i] for i in kept) == full
        after, new_width = cut_values(t, [e for i in kept for e in pieces[i]])
        assert [min(x, k) for x in before] == [min(x, k) for x in after]
        assert global_width < k or new_width >= k
        stats['physical partition tests'] += len(before)
    stats['physical decompositions'] += 1
    return full, filled


def main():
    rng = Random(375)
    stats = Counter()
    spaces = {d: Space(d) for d in (1, 2, 3)}
    for d, space in spaces.items():
        values = range(len(space.points))
        for _ in range(55):
            factors = [set(rng.sample(values, rng.randint(1, min(4, len(values)))))
                       for _ in range(rng.randint(1, 10))]
            reduction(space, factors, 4, stats)
            stats['arbitrary sumsets'] += 1
    # Successive graphic saturations on unequal physical ends identify
    # {0, 1}, then {0, 1, 2}. A single edge 2--3 remains in the minor.
    routes = [(0, 1)] * 3 + [(0, 2), (1, 2), (1, 2)]
    pieces = [[(u, 4 + i), (4 + i, v)] for i, (u, v) in enumerate(routes)]
    full, filled = physical_case(spaces[3], 4, pieces + [[(2, 3)]], stats, graphic=True)
    assert len(filled) == 9 and len(full) == 18
    for code, coordinates in enumerate(spaces[3].points):
        quotient_charge = sum(coordinates) % 3
        assert (code in full) == (quotient_charge in (1, 2))
    space = spaces[2]
    three = [(0, 1), (0, 2), (1, 2)]
    for counts in product(range(4), repeat=3):
        pieces = [[edge] for edge, count in zip(three, counts) for _ in range(count)]
        if pieces:
            physical_case(space, 3, pieces, stats, graphic=True)
    stars = [[(j, center) for j in range(3)] for center in range(3, 7)]
    support, filled = physical_case(space, 3, stars + [[(0, 1)]], stats)
    assert len(support) == 6 and 0 not in support and len(filled) == 3
    physical_case(space, 3, stars + [[(0, 1)]] * 6 + [[(1, 2)]] * 3, stats)
    physical_case(space, 3, [[(0, 3)], [(0, 1)], [(1, 2)]], stats)
    for _ in range(35):
        pieces = [[rng.choice(three)] for _ in range(rng.randrange(1, 6))]
        for center in range(3, rng.randrange(4, 8)):
            pieces.append([(rng.randrange(3), center) for _ in range(rng.randrange(2, 5))])
        physical_case(space, 3, pieces, stats)
    for k, count in stats.items():
        print(f'{k}: {count:,}')


if __name__ == '__main__':
    main()
