"""Exact four-site cut and transfer checks, including networks with feedback."""

from itertools import combinations, permutations, product
from random import Random


def physical_gate():
    edges = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3)]
    rows = set()
    for currents in product((1, -1), repeat=len(edges)):
        div = [0] * 4
        for (u, v), x in zip(edges, currents):
            div[u] += x
            div[v] -= x
        rows.add(tuple(x % 3 for x in (-div[0], -div[1], div[2], div[3])))
    expected = {(a, b, c, d) for a, b, c, d in product(range(3), repeat=4)
                if (a + b - c - d) % 3 == 0 and (a != b or not c or not d)}
    assert rows == expected
    pairs = list(product(range(3), repeat=2))
    for bits in range(1 << len(pairs)):
        inputs = {x for j, x in enumerate(pairs) if bits >> j & 1}
        outputs = {(c, d) for a, b, c, d in rows if (a, b) in inputs}
        assert len(outputs) >= len(inputs)
        if len(outputs) == len(inputs):
            assert outputs == inputs == {(b, a) for a, b in inputs}
    return rows


def nonnegative_compositions(total, k):
    if k == 1:
        yield (total,)
        return
    for a in range(total + 1):
        for tail in nonnegative_compositions(total - a, k - 1):
            yield (a,) + tail


def cut_corners():
    # Vertices are the four contracted corners A,B,C,D. Every intercorner
    # edge crosses at least one tested cut, so six combined edges suffice.
    pairs = list(combinations(range(4), 2))
    original = [3, 3, 2, 2]
    tested = 0
    for total in range(7):
        for counts in nonnegative_compositions(total, 6):
            def width(shore):
                return sum(m for (a, b), m in zip(pairs, counts) if (a in shore) != (b in shore))
            if max(width({0, 2}), width({0, 3})) > 3:
                continue
            for singleton in product((False, True), repeat=4):
                tested += 1
                if any(m and singleton[a] and singleton[b] for (a, b), m in zip(pairs, counts)):
                    # All pairs except CD are diamond edges. The two actual
                    # ears CD cannot be adjacent in an entire diamond bank.
                    continue
                degrees = [original[i] + width({i}) for i in range(4)]
                if all(d == 5 if one else d >= 6 for d, one in zip(degrees, singleton)):
                    raise AssertionError((counts, singleton, degrees))
    return tested


def simple_trails(n, wires):
    # A wire connects a numbered output slot to a numbered input slot.
    ins = sorted(set(range(2*n)) - set(wires.values()))
    trans = list(range(2*n))
    while True:
        seen = set()
        paths = []
        cycles = []
        repeated = None
        for start in ins + list(range(2*n)):
            if start in seen:
                continue
            trail = []
            visits = {}
            pos = start
            while pos is not None and pos not in seen:
                seen.add(pos)
                site = pos // 2
                if site in visits:
                    repeated = visits[site], pos
                    break
                visits[site] = pos
                trail.append(pos)
                pos = wires.get(trans[pos])
            if repeated:
                break
            (paths if start in ins else cycles).append(trail)
        if repeated:
            a, b = repeated
            trans[a], trans[b] = trans[b], trans[a]
            continue
        return cycles, paths, trans


def find_linkage(inputs, outputs, wires):
    """Return the paired output positions of a vertex-disjoint full routing."""
    def paths(site, used):
        if site in used:
            return
        used = used | {site}
        for slot in (2*site, 2*site + 1):
            if slot in wires:
                yield from paths(wires[slot]//2, used)
            else:
                yield outputs.index(slot), used

    def extend(i, used):
        if i == len(inputs):
            return ()
        for end, more in paths(inputs[i]//2, used):
            rest = extend(i+1, more)
            if rest is not None:
                return (end,) + rest
        return None

    return extend(0, set())


def check_network(n, wires, rows):
    cycles, paths, trans = simple_trails(n, wires)
    ins = [trail[0] for trail in paths]
    outs = [trans[trail[-1]] for trail in paths]
    slots = range(2*n)
    partitions = {}
    for a, b, c, d in rows:
        partitions.setdefault((a, b), []).append((c, d))
    def real_outputs(inputs):
        result = set()
        for internal in product(range(3), repeat=len(wires)):
            vin = dict(zip(ins, inputs))
            vin.update(zip(wires.values(), internal))
            vout = dict(zip(wires, internal))
            choices = []
            for j in range(n):
                u = 2*j
                choices.append([v for v in partitions[vin[u], vin[u+1]]
                                if v[0] == vout.get(u, v[0]) and v[1] == vout.get(u+1, v[1])])
            for word in product(*choices):
                result.add(tuple(word[s//2][s%2] for s in outs))
        return result
    def triangular(inputs):
        vin = {i: 0 for trail in cycles for i in trail}
        vout = {trans[i]: 0 for trail in cycles for i in trail}
        for x, trail in zip(inputs, paths):
            for i in trail:
                other = i ^ 1
                vin[i] = x
                x = (x - vin[other] if other in vin else -x) % 3
                vout[trans[i]] = x
        assert all((vin[i], vin[i+1], vout[i], vout[i+1]) in rows for i in range(0, 2*n, 2))
        assert all(vout[i] == vin[j] for i, j in wires.items())
        return tuple(vout[i] for i in outs)
    def reachable(reverse=False):
        reached = {0}
        arcs = [(a//2, b//2) for a, b in wires.items()]
        if reverse:
            arcs = [(b, a) for a, b in arcs]
        for _ in range(n):
            reached.update(b for a, b in arcs if a in reached)
        return len(reached) == n

    strong = n >= 2 and reachable() and reachable(reverse=True)
    sparse = 0
    linkage = find_linkage(ins, outs, wires) if strong and ins else None
    linked_rows = {}
    maps = {}
    for inputs in product(range(3), repeat=len(paths)):
        output = triangular(inputs)
        physical = real_outputs(inputs)
        assert output in physical
        if linkage is not None:
            linked_rows[inputs] = {tuple(y[j] for j in linkage) for y in physical}
        if strong:
            test = {y for y in product(range(3), repeat=len(outs))
                    if sum(v != 0 for v in y) <= 2 and (sum(y) - sum(inputs)) % 3 == 0}
            assert test <= physical
            sparse += len(test)
        if n == 4 and len(wires) == 4 and strong and not any(inputs):
            assert (1, 1, 1, 0) not in physical
        maps[inputs] = output
    assert len(set(maps.values())) == len(maps)
    basis = [tuple(int(k == j) for k in range(len(ins))) for j in range(len(ins))]
    for ins_word, out_word in maps.items():
        assert out_word == tuple(sum(x*maps[e][j] for x, e in zip(ins_word, basis)) % 3
                                 for j in range(len(outs)))
    if linkage is not None:
        for x, neighbors in linked_rows.items():
            assert x in neighbors
            reachable_words = {x}
            frontier = [x]
            while frontier:
                for y in linked_rows[frontier.pop()] - reachable_words:
                    reachable_words.add(y)
                    frontier.append(y)
            assert reachable_words == {y for y in linked_rows if (sum(x)-sum(y)) % 3 == 0}
    return len(maps), len(cycles), sparse, len(linked_rows)


def check_ring_expansion(rows):
    states = 0
    for r in range(3, 8):
        words = list(product(range(3), repeat=r))

        def reflect(x, i):
            out = list(x)
            j = (i + 1) % r
            out[i] = -x[i] % 3
            out[j] = (x[j] - x[i]) % 3
            assert (x[i], 0, out[i], -x[i] % 3) in rows
            assert (x[j], -x[i] % 3, out[j], 0) in rows
            return tuple(out)

        orbits = {}
        for x in words:
            orbit = ('zero',) if not any(x) else ('total', sum(x) % 3)
            orbits.setdefault(orbit, set()).add(x)
            for i in range(r):
                j, k = (i + 1) % r, (i + 2) % r
                changed = x
                for index in (j, i, j, i):
                    changed = reflect(changed, index)
                expected = list(x)
                expected[j] = (expected[j] - x[i]) % 3
                expected[k] = (expected[k] + x[i]) % 3
                assert changed == tuple(expected)
        for orbit in orbits.values():
            frontier = [next(iter(orbit))]
            visited = set(frontier)
            while frontier:
                x = frontier.pop()
                for i in range(r):
                    y = reflect(x, i)
                    if y not in visited:
                        visited.add(y)
                        frontier.append(y)
            assert visited == orbit
        states += len(words)
    return states


def check_affine_generators():
    def reflect(x, i, j):
        v = list(x)
        v[i] = -x[i] % 3
        v[j] = (x[j] - x[i]) % 3
        return tuple(v)

    def along(path):
        if len(path) == 2:
            return [tuple(path)]
        mid = len(path)//2
        a, b = along(path[:mid+1]), along(path[mid:])
        return a + b + a + b + a

    simulated = subsets = 0
    for t in range(2, 11):
        h = t - 1
        bound = 5**((h-1).bit_length())
        basis = [tuple(int(i == j) for i in range(t)) for j in range(t)]
        for start in range(t):
            for length in range(1, t):
                path = [(start+k) % t for k in range(length+1)]
                word = along(path)
                assert len(word) <= bound
                for x in basis:
                    v = x
                    for i, j in word:
                        v = reflect(v, i, j)
                    assert v == reflect(x, path[0], path[-1])
                    simulated += 1
        for x in basis:
            for j in range(h):
                y = list(x)
                # The linear part of the last-coordinate reflection is its own inverse.
                y[j] = (sum(x[:h]) + x[j]) % 3
                y[h] = (sum(x) - sum(y[:h])) % 3
                result = reflect(y, h, j)
                assert result[j] == (x[j]-sum(x)) % 3
                assert all(result[k] == x[k] for k in range(h) if k != j)
        if t > 3:
            continue
        group = {tuple(basis)}
        queue = list(group)
        while queue:
            matrix = queue.pop()
            for i in range(t):
                result = tuple(reflect(x, i, (i+1) % t) for x in matrix)
                if result not in group:
                    group.add(result)
                    queue.append(result)
        expected = 3**h
        for i in range(h):
            expected *= 3**h - 3**i
        assert len(group) == expected
        diameter_bound = (4*h*h+6*h)*bound
        for total in range(3):
            orbit = [x for x in product(range(3), repeat=t)
                     if any(x) and sum(x) % 3 == total]
            for mask in range(1, 1 << len(orbit)):
                selected = {x for i, x in enumerate(orbit) if mask >> i & 1}
                available = selected | {reflect(x, i, (i+1) % t)
                                        for x in selected for i in range(t)}
                assert diameter_bound*len(orbit)*(len(available)-len(selected)) >= (
                    len(selected)*(len(orbit)-len(selected)))
                subsets += 1
    return simulated, subsets


def main():
    rows = physical_gate()
    checked = cut_corners()
    ring_words = check_ring_expansion(rows)
    simulations, subsets = check_affine_generators()
    rng = Random(375)
    configs = set()
    for n in (1, 2):
        slots = tuple(range(2*n))
        for k in range(2*n + 1):
            for outputs in combinations(slots, k):
                for inputs in permutations(slots, k):
                    configs.add((n, tuple(zip(outputs, inputs))))
    for n in (3, 4):
        slots = list(range(2*n))
        for _ in range(12):
            m = 2*n - rng.choice((1, 2, 3))
            outs, ins = rng.sample(slots, m), rng.sample(slots, m)
            configs.add((n, tuple(sorted(zip(outs, ins)))))
    configs.add((3, ((0, 2), (1, 4), (2, 0), (4, 1))))
    configs.add((4, ((0, 2), (2, 4), (4, 6), (6, 0))))
    maps = cycles = sparse_words = linked_words = 0
    for n, wires in sorted(configs):
        count, closed, sparse, linked = check_network(n, dict(wires), rows)
        linked_words += linked
        sparse_words += sparse
        maps += count
        cycles += bool(closed)
    print(f'{len(rows)} physical transfers, 512 subset images, {checked} corner/shore assignments')
    print(f'{len(configs)} labelled networks, {cycles} with closed trails in the decomposition')
    print(f'{maps} boundary vectors verified by native transfers')
    print(f'{sparse_words} balanced sparse-output words checked on strong regions')
    print(f'{linked_words} exact word neighborhoods checked in vertex-disjointly linked regions')
    print(f'{simulations} balanced-recursion basis images and {subsets} orbit expansion inequalities')
    print(f'{ring_words} ring states checked for their physical reflections, commutators and exact orbits')


if __name__ == '__main__':
    main()
