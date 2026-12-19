"""Check the cut-root parity test, opposite-type counts and triangle sectors."""

from collections import Counter
from itertools import combinations, product

from verify_private_bisection_entropy import flows


def physical(n, edges):
    result = Counter()
    exponent = {1: 0, 3: 1, 4: 2, 2: 3}
    for residues in flows(n, edges):
        out = [[] for _ in range(n)]
        for (v, w), a in zip(edges, residues):
            out[v].append(a)
            out[w].append(-a % 5)
        t = [exponent[next(a for a in row if row.count(a) == 2)] for row in out]
        assert t.count(0) == t.count(2) and t.count(1) == t.count(3)
        result[sum(1 << i for i, a in enumerate(t) if a % 2)] += 1
    return result


def crossing_count(n, edges, bank):
    side = [(bank >> i) & 1 for i in range(n)]
    crossing = [[] for _ in side]
    coboundaries = [0] * n
    pattern = 0
    for j, (v, w) in enumerate(edges):
        coboundaries[v] |= 1 << j
        coboundaries[w] |= 1 << j
        if side[v] == side[w]:
            pattern |= 1 << j
        else:
            crossing[v].append((w, j))
            crossing[w].append((v, j))

    def reach(start, skip=None):
        paths = {start: 0}
        tree = set()
        order = [start]
        for v in order:
            for w, j in crossing[v]:
                if w not in paths and j != skip:
                    order.append(w)
                    paths[w] = paths[v] ^ (1 << j)
                    tree.add(j)
        return paths, tree

    covered = set()
    generators = coboundaries.copy()
    comp = {}
    label = {}
    trees = 0
    for start in range(n):
        if start in covered:
            continue
        paths, tree = reach(start)
        covered.update(paths)
        extras = {j for v in paths for _, j in crossing[v]} - tree
        if len(extras) > 1:
            return 0
        if extras:
            j, = extras
            start, end = edges[j]
            paths, tree = reach(start, skip=j)
            generators.append(paths[end] ^ (1 << j))
            if side[start] == 0:
                pattern |= 1 << j
        else:
            for v, path in paths.items():
                comp[v] = trees
                label[v] = path
            trees += 1
        for v, path in paths.items():
            if v == start or side[v]:
                continue
            parent_edge = next(j for w, j in crossing[v]
                               if j in tree and paths[w] == path ^ (1 << j)
                               and paths[w].bit_count() < path.bit_count())
            pattern |= 1 << parent_edge

    basis = {}

    def reduce_vector(vec):
        for i in sorted(basis, reverse=True):
            if vec >> i & 1:
                vec ^= basis[i]
        return vec

    physical_rank = 0
    for j, vec in enumerate(generators):
        vec = reduce_vector(vec)
        if vec:
            basis[vec.bit_length() - 1] = vec
        if j + 1 == n:
            physical_rank = len(basis)
    if trees % 2:
        return 0
    candidates = [[] for _ in range(trees)]
    for v, w in edges:
        if side[v] != side[w] or v not in comp or w not in comp or comp[v] == comp[w]:
            continue
        a, b = comp[v], comp[w]
        gain = reduce_vector(label[v] ^ label[w])
        candidates[a].append((b, gain))
        candidates[b].append((a, gain))

    def complete(open_trees, target):
        if not open_trees:
            return int(target == 0)
        a = min(open_trees)
        return sum(complete(open_trees - {a, b}, target ^ gain)
                   for b, gain in candidates[a] if b in open_trees)

    components = n - physical_rank
    unicycles = len(generators) - n
    independent_cycles = len(basis) - physical_rank
    return 2 ** (components + unicycles - independent_cycles) * complete(
        set(range(trees)), reduce_vector(pattern))


def square_count(n, edges, bank):
    parts = [{i for i in range(n) if bank >> i & 1}, {i for i in range(n) if not bank >> i & 1}]
    adj = {i: {w if v == i else v for v, w in edges if i in (v, w)} for i in range(n)}
    count = 0
    for part in parts:
        constraints = {i: adj[i] & part for i in part}
        for v in set(range(n)) - part:
            u, w = sorted(adj[v] & part)
            constraints[u].add(w)
            constraints[w].add(u)
        colors = {}
        for u in part:
            if u in colors:
                continue
            count += 1
            colors[u] = 0
            order = [u]
            for v in order:
                for w in constraints[v]:
                    if w not in colors:
                        colors[w] = 1 - colors[v]
                        order.append(w)
                    if colors[w] == colors[v]:
                        return 0
    return 2 ** count

def triangle_count(n, base):
    inc = [[] for _ in range(n)]
    for i, j in base:
        inc[i].append(j)
        inc[j].append(i)
    seams = {(i, j): (i, inc[i].index(j)) for i, row in enumerate(inc) for j in row}
    template = []
    for port in range(3):
        first, second = [j for j in range(3) if j != port]
        for t in (0, 2):
            row = [None] * 3
            row[first] = t
            row[second] = t ^ 2
            template.append(row)
    success = 0
    for local in product(template, repeat=n):
        value = [x for row in local for x in row]
        def vid(i, j):
            v, k = seams[i, j]
            return 3 * v + k
        links = [(vid(i, j), vid(j, i)) for i, j in base]
        if any(value[a] == value[b] for a, b in links):
            continue
        for a, b in links:
            if value[a] is None:
                value[a] = (value[b] + 3) % 4
            elif value[b] is None:
                value[b] = (value[a] + 3) % 4
        predecessors = [0] * (3 * n)
        for a, b in links + [(3*i+j, 3*i+(j+1)%3) for i in range(n) for j in range(3)]:
            diff = (value[a] - value[b]) % 4
            if diff == 1:
                predecessors[a] += 1
            elif diff == 3:
                predecessors[b] += 1
        success += all(x == 1 for x in predecessors)
    return success


if __name__ == "__main__":
    cube = [(i, i ^ bit) for i in range(8) for bit in (1, 2, 4) if i < i ^ bit]
    labels = list(combinations(range(5), 2))
    petersen = [(i, j) for i, a in enumerate(labels) for j, b in enumerate(labels[:i])
                if set(a).isdisjoint(b)]
    for n, edges in ((8, cube), (10, petersen)):
        direct = physical(n, edges)
        for bank in range(1 << n):
            assert crossing_count(n, edges, bank) == direct[bank]
            flags = [(bank >> i) & 1 for i in range(n)]
            degrees = [0] * n
            for i, j in edges:
                if flags[i] != flags[j]:
                    degrees[i] += 1
                    degrees[j] += 1
            if all(k == 2 for k in degrees):
                assert square_count(n, edges, bank) == direct[bank]
            if n == 10 and all(not (flags[i] and flags[j]) for i, j in edges):
                assert direct[bank] == 0
        print(f"{n} vertices, {sum(direct.values())} physical flows, {1 << n} prescribed banks")
    full = list(combinations(range(4), 2))
    bicubic = [(i, j) for i in range(3) for j in range(3, 6)]
    assert triangle_count(4, full) == 0 and triangle_count(6, bicubic) == 24
    print("Triangle expansions have exactly 0 and 24 independent odd-bank flows")
