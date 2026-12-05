"""Check connected prescribed smoothings and their native Klein colours."""

from functools import lru_cache
from itertools import combinations, product
from random import Random

from verify_fifteen_cell_colouring_parity import extend, reduce_column
from verify_prescribed_quintic_smoothing import cographic_columns, construct


def trace(ordinary, stars, pairs):
    through = {}
    for v, (a, b) in enumerate(pairs):
        through[v, a] = b
        through[v, b] = a
    used = set()
    paths = []
    for v, star in enumerate(stars):
        for e in star:
            if (v, e) in through or e in used:
                continue
            head = v
            route = []
            while e is not None:
                assert e not in used
                used.add(e)
                route.append(e)
                a, b = ordinary[e]
                head = a + b - head
                e = through.get((head, e))
            paths.append((v, head, tuple(route)))
    assert len(used) == len(ordinary)
    return paths


def native_row(edges, stars):
    for rest in product((1, -1), repeat=len(edges)-1):
        word = (1,) + rest
        outward = [[word[e] if edges[e][0] == v else -word[e] for e in star]
                   for v, star in enumerate(stars)]
        if all(not sum(row) % 3 for row in outward):
            return outward
    raise AssertionError('fixture has no punctured row')


def standard_colouring(cubic, n, required):
    for matching in combinations(range(len(cubic)), n // 2):
        if not required.issubset(matching):
            continue
        if len({v for e in matching for v in cubic[e]}) != n:
            continue
        colours = {e: 1 for e in matching}
        remaining = [[i for i, edge in enumerate(cubic) if v in edge and i not in colours]
                     for v in range(n)]
        if any(len(incident) != 2 for incident in remaining):
            continue
        good = True
        for e, (start, _) in enumerate(cubic):
            if e in colours:
                continue
            vertex, current, edge = start, 2, e
            while edge not in colours:
                colours[edge] = current
                a, b = cubic[edge]
                vertex = a + b - vertex
                x, y = remaining[vertex]
                edge = y if x == edge else x
                current ^= 1
            if colours[edge] != current:
                good = False
                break
        if good:
            return colours
    raise AssertionError('no cubic factorization with specified internal edges')


def check_rectangles(edges, paths, cubic, colours, sign, bad):
    n = len(sign)
    u, v = cubic[-1]
    B = {i for i in range(n) if sign[i] == sign[u]}
    assert v not in B
    routes = [route for _, _, route in paths] + [(len(edges)-1,)]
    central_colour = colours[len(cubic)-1]
    bad_colour, = {colours[i] for i in bad}
    other_colour, = {1, 2, 3} - {central_colour, bad_colour}

    def partner(vertex, colour):
        edge, = [edge for i, edge in enumerate(cubic)
                 if colours[i] == colour and vertex in edge]
        return sum(edge)-vertex

    def route_matching(colour, positive):
        divergence = [0] * n
        for i, (start, end) in enumerate(cubic):
            if colours[i] != colour:
                continue
            assert (start in positive) != (end in positive)
            orient = 1 if start in positive else -1
            site = start
            for eid in routes[i]:
                a, b = edges[eid]
                assert site in (a, b)
                next_site = a + b - site
                divergence[site] += orient
                divergence[next_site] -= orient
                site = next_site
            assert site == end
        assert divergence == [1 if i in positive else -1 for i in range(n)]

    def check_phase(positive, active, pivot_pos, pivot_neg):
        plus = [pivot_pos, partner(pivot_pos, active)]
        minus = [pivot_neg, partner(pivot_neg, active)]
        assert len(set(plus + minus)) == 4
        for c in {1, 2, 3} - {active}:
            route_matching(c, positive)
        for i, j in product(plus, minus):
            route_matching(active, (positive - {i}) | {j})
        owners = {}
        for ends in (plus, minus):
            eid, = [i for i, edge in enumerate(cubic)
                    if set(edge) == set(ends) and colours[i] == active]
            owners[tuple(ends)] = {z for j in routes[eid] for z in edges[j]}
        active_edges = [j for i in range(len(cubic)) if colours[i] == active
                        for j in routes[i]]
        witnesses = 0
        cuts = []
        deficient = []
        for mask in range(1, 2**n-1):
            shore = {i for i in range(n) if (mask >> i) & 1}
            demand = 2 * len(positive & shore) - len(shore)
            width = sum((edges[j][0] in shore) != (edges[j][1] in shore)
                        for j in active_edges)
            sizes = {c: sum((edges[j][0] in shore) != (edges[j][1] in shore)
                           for i in range(len(cubic)) if colours[i] == c for j in routes[i])
                     for c in (1, 2, 3)}
            cuts.append((shore, demand, width, sizes))
            if demand > width:
                deficient.append(shore)
                witnesses += 1
                assert demand == width + 2
                assert owners[tuple(plus)] <= shore
                assert owners[tuple(minus)].isdisjoint(shore)
        swaps = mixed = 0
        if deficient:
            inner = set.intersection(*deficient)
            outer = set(range(n)) - set.union(*deficient)
            for i, j in product(positive, set(range(n))-positive):
                delta = [(d + 2*((j in shore)-(i in shore)), width, sizes)
                         for shore, d, width, sizes in cuts]
                repaired = all(x <= width for x, width, _ in delta)
                assert repaired == (i in inner and j in outer)
                if not repaired:
                    continue
                swaps += 1
                native = all(2*x <= sum(sizes.values())-width for x, width, sizes in delta)
                two_paths = all(sum(sizes.values())-width + 2*d >= 4
                                for shore, d, width, sizes in cuts if i in shore and j not in shore)
                assert native == two_paths
                if native and not all(x <= min(sizes.values()) for x, _, sizes in delta):
                    mixed += 1
        return witnesses, swaps, mixed

    first = check_phase(B, bad_colour, u, v)
    second = check_phase((B - {u}) | {v}, other_colour, v, u)
    return tuple(a+b for a, b in zip(first, second))


def fixture(n, edges):
    mark = edges[-1]
    ordinary = edges[:-1]
    stars = [[i for i, edge in enumerate(ordinary) if v in edge] for v in range(n)]
    outward = native_row(ordinary, stars)
    rest = [v for v in range(n) if v not in mark]
    minorities = [stars[v][outward[v].index(-1 if sum(outward[v]) > 0 else 1)] for v in rest]
    base = cographic_columns(stars, len(ordinary))

    @lru_cache(maxsize=None)
    def roots(arms):
        basis, partners = {}, {}
        for v, a in zip(mark, arms):
            for t, sign in zip(stars[v], outward[v]):
                if sign != -outward[v][stars[v].index(a)]:
                    continue
                grown = extend(basis, base[t] ^ base[a])
                if grown is not None:
                    partners[v] = t
                    basis = grown
                    break
            else:
                raise AssertionError('quartic root stalled')
        return [reduce_column(c, basis) for c in base], partners

    all_arms = list(product(*stars))
    choices = all_arms if n == 4 else Random(375).sample(all_arms, 1000)
    statuses = [0, 0]
    replay_counts = [0, 0, 0]
    masks = list(product((1, -1), repeat=n-1))
    for arms in choices:
        cols, protected = roots(tuple(arms[v] for v in mark))
        unprotected, _ = construct(cols, [stars[v] for v in rest],
                                   [arms[v] for v in rest], minorities)
        partner = {**protected, **{v: unprotected[j] for j, v in enumerate(rest)}}
        paths = trace(ordinary, stars, [(a, partner[v]) for v, a in enumerate(arms)])
        cubic = [(u, v) for u, v, _ in paths] + [mark]
        assert all(u != v for u, v in cubic)
        for cut in range(1, 2 ** (n-1)):
            assert sum(((cut >> v) ^ (cut >> w)) & 1 for v, w in cubic) >= 2
        candidates = []
        for tail in masks:
            sign = (1,) + tail
            if sign[mark[0]] == sign[mark[1]]:
                continue
            bad = {j for j, (v, w) in enumerate(cubic) if sign[v] == sign[w]}
            if not bad or (len(bad) == 2 and all(
                    sum(1 for j in bad if root in cubic[j]) == 1 for root in mark)
                    and sum(set(edge) == set(mark) for edge in cubic) == 1):
                candidates.append((sign, bad))
        assert candidates
        sign, bad = min(candidates, key=lambda item: len(item[1]))
        statuses[bool(bad)] += 1
        colours = standard_colouring(cubic, n, bad)
        if bad:
            counts = check_rectangles(edges, paths, cubic, colours, sign, bad)
            replay_counts = [a+b for a, b in zip(replay_counts, counts)]
        native = {len(ordinary): colours[len(paths)]}
        for j, (_, _, route) in enumerate(paths):
            for e in route:
                native[e] = colours[j]
        for v in range(n):
            entries = [native[e] for e, ends in enumerate(edges) if v in ends]
            assert sorted(entries.count(k) for k in (1, 2, 3)) == [1, 1, 3]
            assert entries.count(native[arms[v]]) == 3
    return len(choices), statuses, replay_counts


if __name__ == '__main__':
    small = list(combinations(range(4), 2)) + [(0, 1), (1, 2), (2, 3), (0, 3)]
    for n, edges in ((4, small), (6, list(combinations(range(6), 2)))):
        print(n, 'sites, prescribed-arm tests:', fixture(n, edges))
