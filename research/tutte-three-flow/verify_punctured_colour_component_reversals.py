"""Compare native terminal words with component reversals and coloured root switches."""
from collections import Counter
from itertools import combinations, islice, product
from verify_common_sign_bases import directions, divergence, subflow
from verify_fifteen_cell_colouring_parity import extend, reduce_column


class Parts:
    def __init__(self, n):
        self.parent = list(range(n))

    def find(self, v):
        while self.parent[v] != v:
            v = self.parent[v]
        return v

    def join(self, indices):
        for i in indices[1:]:
            self.parent[self.find(i)] = self.find(indices[0])


def layout(n, arcs):
    return [[i for i, edge in enumerate(arcs) if v in edge] for v in range(n)]


def split(stars, pairs, size):
    cs = Parts(size)
    for s, ab in zip(stars, pairs):
        cs.join(ab)
        cs.join([i for i in s if i not in ab])
    return [cs.find(i) for i in range(size)]


def terminal_groups(stars, groups):
    ports = stars[0] + stars[1]
    return [tuple(j for j, e in enumerate(ports) if groups[e] == g)
            for g in set(groups)]


def boundary_mask(arcs, ports):
    return sum(1 << j for j, i in enumerate(ports) if arcs[i][0] < 2)


def all_reversals(parts, baseline):
    words = {baseline}
    for group in parts:
        mask = sum(1 << j for j in group)
        words |= {x ^ mask for x in words}
    return words


def reduced_trails(arcs, stars, pairs):
    through, stops = {}, []
    for v, (s, ab) in enumerate(zip(stars, pairs)):
        a, b = ab
        through[v, a], through[v, b] = b, a
        stops.extend((v, j) for j in s if j not in ab)
    used, result = set(), []
    for origin, j in stops:
        if j in used:
            continue
        v = origin
        edges = []
        while j not in used:
            used.add(j)
            edges.append(j)
            a, b = arcs[j]
            v = a if v == b else b
            if (v, j) not in through:
                result.append((origin, v, edges))
                break
            j = through[v, j]
    return result, used


def direct_exterior_trail(arcs, stars, pairs):
    # Cutting all root incidences leaves any terminal-to-terminal through trail exposed.
    actual = [(-1, -2), (-1, -2)] + list(pairs)
    trails, used = reduced_trails(arcs, stars, actual)
    return len(used) != len(arcs) or any(a < 2 and b < 2 for a, b, _ in trails)


def check_root_free(n, arcs, base):
    inside = tuple(a for a in arcs if min(a) >= 2)
    exists = subflow(n, inside, base) is not None
    obstruction = False
    for mask in range(1, 1 << (n - 2)):
        side = {z for z in range(2, n) if mask >> (z - 2) & 1}
        cross = [(a, b) for a, b in inside if (a in side) != (b in side)]
        if len(cross) == 1 and cross[0][1] in side:
            root_sum = sum((a in side) - (b in side) for a, b in arcs if min(a) < 2)
            obstruction |= root_sum == 4
    assert exists != obstruction


def cut_terminal_sides(arcs, pairs, removed):
    def split_site(v, edge):
        if v < 2:
            return (v, edge)
        return (v, int(edge in pairs[v - 2]))

    adj = {}
    for j, (a, b) in enumerate(arcs):
        x, y = split_site(a, j), split_site(b, j)
        adj.setdefault(x, [])
        adj.setdefault(y, [])
        if j != removed:
            adj[x].append(y)
            adj[y].append(x)

    def reach(start):
        seen = {start}
        stack = [start]
        while stack:
            for z in adj[stack.pop()]:
                if z not in seen:
                    seen.add(z)
                    stack.append(z)
        return seen

    v, w = arcs[removed]
    one = reach(split_site(v, removed))
    other = reach(split_site(w, removed))
    assert one.isdisjoint(other)
    return [[v for v, j in chunk if v < 2] for chunk in (one, other)]


def switched_barriers(arcs, stars, colours, pairs, choices, groups, old, counts):
    for i, ab in enumerate(pairs):
        other = next(ab2 for ab2 in choices[i] if ab2 != ab)
        if groups[ab[1]] == groups[other[1]]:
            continue
        modified = list(pairs)
        modified[i] = other
        newparts = terminal_groups(stars, split(stars[2:], modified, len(arcs)))
        if len(newparts) == 1:
            counts['connected one-site exchanges'] += 1
            continue
        words = all_reversals(newparts, old)
        if any((w & 15).bit_count() != 2 for w in words):
            counts['positive one-site exchanges'] += 1
            continue
        assert len(newparts) == 2 and () not in newparts
        roots = []
        for edge in (ab[1], other[1]):
            assert colours[edge] == 1
            sides = sorted(cut_terminal_sides(arcs, pairs, edge), key=len)
            assert list(map(len, sides)) == [1, 3]
            roots.append(sides[0][0])
        assert roots[0] == roots[1]
        counts['synchronized colour-one bridges'] += 1


def check_colours(n, arcs, stars, minor, base, counts):
    ports = stars[0] + stars[1]
    old = boundary_mask(arcs, ports)
    for phase in (1, -1):
        first = subflow(n, arcs, [2 * phase, -2 * phase] + base[2:])
        assert first is not None
        remaining = tuple(a for a in arcs if a not in first)
        second = subflow(n, remaining, [-phase, phase] + base[2:])
        assert second is not None
        colours = [1 if a in first else 2 if a in second else 3 for a in arcs]
        counts['root decompositions'] += 1
        choices = [[(m, j) for j in s if j != m and colours[j] == colours[m]]
                   for m, s in zip(minor, stars[2:])]
        assert all(len(c) == 2 for c in choices)
        for pairs in product(*choices):
            groups = split(stars[2:], pairs, len(arcs))
            parts = terminal_groups(stars, groups)
            if () in parts or direct_exterior_trail(arcs, stars, pairs):
                continue
            words = all_reversals(parts, old)
            if any((w & 15).bit_count() != 2 for w in words):
                counts['positive component tests'] += 1
                continue
            assert len(parts) <= 2
            if len(parts) == 2:
                counts['two-component exteriors'] += 1
                switched_barriers(arcs, stars, colours, pairs, choices, groups, old, counts)
                for group in parts:
                    assert len(group) == 4
                    assert len({colours[ports[j]] for j in group}) == 2
                    for before in [True, False]:
                        assert sum(colours[ports[j]] == 1 and (j < 4) == before
                                   for j in group) == 1
            mark = len(arcs)
            newarcs = list(arcs) + [(1, 0)]
            newstars = layout(n, newarcs)
            rootpairs = [[(mark, j) for j in s if colours[j] == 1] for s in stars[:2]]
            assert list(map(len, rootpairs)) == [2, 2]
            sign = [-phase, phase] + base[2:]
            for left, right in product(*rootpairs):
                trails, used = reduced_trails(newarcs, newstars, (left, right) + pairs)
                assert len(used) == len(newarcs)
                cc = Parts(n)
                newcolours = colours + [1]
                for a, b, path in trails:
                    cc.join([a, b])
                    assert len({newcolours[j] for j in path}) == 1
                assert len({cc.find(v) for v in range(n)}) == 1
                carrier = next(t for t in trails if mark in t[2])
                assert min(carrier[:2]) >= 2
                bad = [t for t in trails if sign[t[0]] == sign[t[1]]]
                assert len(bad) == 2
                assert all(min(a, b) < 2 <= max(a, b) and colours[path[0]] == 1
                           for a, b, path in bad)
                assert len({v for a, b, path in bad + [carrier] for v in [a, b]}) == 6
                counts['connected properly coloured cubic smoothings'] += 1


def binary_basis(columns):
    basis = {}
    for col in columns:
        larger = extend(basis, col)
        if larger is not None:
            basis = larger
    return basis


def four_terminal_data(stars, edge_count):
    # Both roots have been opened into separate leaves, one per incidence.
    leaf_stars = [[j] for j in stars[0] + stars[1]]
    masks = [sum(1 << j for j in star) for star in leaf_stars + stars[2:]]
    cuts = binary_basis(masks)
    columns = [reduce_column(1 << j, cuts) for j in range(edge_count)]
    target = (1,) * 4 + (0,) * (len(masks) - 4)
    join = next(mask for mask in range(1 << edge_count)
                if all((mask & star).bit_count() % 2 == bit
                       for star, bit in zip(masks, target)))
    return columns, join


def compare_four_terminals(stars, arcs, options, words, columns, join, counts):
    ports = stars[0] + stars[1]
    old = boundary_mask(arcs, ports)
    signs = [1 if old >> j & 1 else -1 for j in range(4)]
    pairs_of_ports = list(combinations(range(4), 2))
    joint_counts = Counter()
    response = set()
    energy = successes = table_count = 0
    for pairs in product(*options):
        groups = split(stars[2:], pairs, len(arcs))
        parts = terminal_groups(stars, groups)
        reversed_words = all_reversals(parts, old)
        response.update(reversed_words)
        charges = [sum(signs[j] for j in part if j < 4) for part in parts]
        score = sum(v * v for v in charges)
        energy += score
        repair = any((w & 15).bit_count() != 2 for w in reversed_words)
        assert repair == (score > 0)
        successes += repair
        for i, j in pairs_of_ports:
            joint_counts[i, j] += groups[ports[i]] == groups[ports[j]]
        ordinary = [columns[m] ^ columns[t] for m, t in pairs]
        weighted = [col << 1 | ((join >> m) ^ (join >> t)) & 1
                    for (m, t), col in zip(pairs, ordinary)]
        inconsistent = len(binary_basis(weighted)) > len(binary_basis(ordinary))
        assert inconsistent == any(sum(j < 4 for j in p) % 2 for p in parts)
        counts['four-terminal binary systems'] += 1
        counts['odd four-terminal systems'] += inconsistent
        table_count += 1
    assert response == words
    assert energy == 4 * table_count + 2 * sum(
        signs[i] * signs[j] * joint_counts[i, j] for i, j in pairs_of_ports)
    assert 2 * successes <= energy <= 8 * successes
    assert bool(energy) == any((w & 15).bit_count() != 2 for w in words)
    counts['exact six-marginal identities'] += 1


def fixture(n, edges, limit, exact):
    stars = layout(n, edges)
    assert list(map(len, stars)) == [4, 4] + [5] * (n - 2)
    ports = stars[0] + stars[1]
    words = set()
    if exact:
        columns, join = four_terminal_data(stars, len(edges))
        for arcs in directions(edges):
            if all(d % 3 == 0 for d in divergence(n, arcs)[2:]):
                words.add(boundary_mask(arcs, ports))
    valid = (arcs for arcs in directions(edges) if all(d % 3 == 0 for d in divergence(n, arcs)))
    counts = Counter()
    for arcs in islice(valid, limit):
        counts['puncture orientations'] += 1
        base = [d // 3 for d in divergence(n, arcs)]
        minors = [next(j for j in stars[v] if (arcs[j][0] == v) != (base[v] > 0))
                  for v in range(2, n)]
        check_root_free(n, arcs, base)
        if exact:
            options = [[(m, j) for j in s if j != m] for m, s in zip(minors, stars[2:])]
            compare_four_terminals(stars, arcs, options, words, columns, join, counts)
            counts['eight-port response comparisons'] += 1
        check_colours(n, arcs, stars, minors, base, counts)
    return counts


if __name__ == '__main__':
    six = [p for p in combinations(range(6), 2) if p != (0, 1)]
    counts = fixture(6, six, None, True)
    order = [0, 2, 1, 3, 4, 5, 6, 7]
    octagon = {tuple(sorted((v, (v + 1) % 8))) for v in range(8)}
    eight = [(i, j) for i, j in combinations(range(8), 2)
             if tuple(sorted((order[i], order[j]))) not in octagon and (i, j) != (0, 1)]
    counts += fixture(8, eight, 20, False)
    assert counts['positive component tests'] and counts['connected properly coloured cubic smoothings']
    print(dict(sorted(counts.items())))
