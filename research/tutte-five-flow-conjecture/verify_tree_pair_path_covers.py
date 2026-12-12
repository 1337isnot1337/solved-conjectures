"""Exact cut, circulation and path-rotation checks for two-tree contractions."""

from collections import Counter, deque
from itertools import product
from random import Random


def masks_and_incidence(n, edges):
    ends = [0] * n
    for i, (u, v) in enumerate(edges):
        ends[u] |= 1 << i
        ends[v] |= 1 << i
    return ends


def components(n, edges, mask):
    neighbors = [[] for _ in range(n)]
    for i, (u, v) in enumerate(edges):
        if mask >> i & 1:
            neighbors[u].append(v)
            neighbors[v].append(u)
    if any(len(row) > 2 for row in neighbors):
        return None
    labels = [-1] * n
    odd_cycles = paths = 0
    for v in range(n):
        if labels[v] >= 0:
            continue
        bank = [v]
        labels[v] = v
        for x in bank:
            for y in neighbors[x]:
                if labels[y] < 0:
                    bank.append(y)
                    labels[y] = v
        if all(len(neighbors[x]) == 2 for x in bank):
            odd_cycles += len(bank) % 2
        else:
            paths += 1
    return labels, paths, odd_cycles


def audit_rotations(n, edges):
    ends = masks_and_incidence(n, edges)
    states = {mask: components(n, edges, mask) for mask in range(1 << len(edges))}
    counts = Counter()
    for mask, state in states.items():
        if state is None or state[2]:
            continue
        labels, paths, _ = state
        for i, (p, q) in enumerate(edges):
            if mask >> i & 1:
                continue
            for u, v in ((p, q), (q, p)):
                if (mask & ends[u]).bit_count() >= 2:
                    continue
                at_pivot = mask & ends[v]
                augmented = mask | (1 << i)
                if at_pivot.bit_count() < 2:
                    joined = states[augmented]
                    assert joined is not None and joined[1] == paths - 1
                    if labels[u] != labels[v]:
                        assert joined[2] == 0
                        counts["merge"] += 1
                    else:
                        counts["odd close" if joined[2] else "even close"] += 1
                    continue
                legal = 0
                for j, (s, t) in enumerate(edges):
                    if not at_pivot >> j & 1:
                        continue
                    w = t if s == v else s
                    after = augmented ^ (1 << j)
                    rotated = states[after]
                    if rotated is None or rotated[1] != paths or rotated[2]:
                        continue
                    # A cut on the wrong side of the same path could split
                    # off an even cycle. The correct rotation keeps all
                    # original sites of the moving path connected.
                    if labels[u] == labels[v] and any(
                        rotated[0][z] != rotated[0][u]
                        for z in range(n) if labels[z] == labels[u]
                    ):
                        continue
                    legal += 1
                    for z in range(n):
                        before_count = 2 - (ends[z] & mask).bit_count()
                        after_count = 2 - (ends[z] & after).bit_count()
                        assert after_count == before_count + (z == w) - (z == u)
                    assert (ends[w] & ~after & ~(1 << j)).bit_count() >= 1
                    counts["rotation"] += 1
                    if ends[w] & after == 0:
                        counts["land at singleton"] += 1
                assert legal == (1 if labels[u] == labels[v] else 2)
    return counts


def caterpillars(second):
    k = len(second)
    m = k - 2
    owners = [0] + list(range(m)) + [m - 1]
    edges = [(u, u + 1) for u in range(m - 1)]
    edges += [(m + u, m + u + 1) for u in range(m - 1)]
    inverse = {label: i for i, label in enumerate(second)}
    edges += [(u, m + owners[inverse[i]]) for i, u in enumerate(owners)]
    return edges


def star_signs(m, phases):
    return [phases[side] * (-1) ** i for side in range(2) for i in range(m)]


def cut_audit(k, second):
    m = k - 2
    n = 2 * m
    edges = caterpillars(second)
    endpoint_sites = (0, m - 1, m, n - 1)
    cases = []
    for phase in ((1, -1), (1, 1)):
        signs = star_signs(m, phase)
        if sum(signs):
            continue
        failing = []
        for shore in range(1, 1 << (n - 1)):
            inside = [(shore >> v) & 1 for v in range(n)]
            crossing = [(i, u if inside[u] else v) for i, (u, v) in enumerate(edges)
                        if inside[u] != inside[v]]
            total = sum(s for s, chosen in zip(signs, inside) if chosen)
            d = len(crossing)
            signed_tokens = sum(signs[v] for v in endpoint_sites if inside[v])
            signed_cut = sum(signs[z] for i, z in crossing if i < 2 * (m - 1))
            assert 2 * total == signed_cut + signed_tokens
            bad = 5 * abs(total) > 3 * d
            if d >= 3:
                assert bad == (d == 6 and abs(signed_tokens) == 2
                               and abs(signed_cut + signed_tokens) == 8)
            if bad:
                failing.append(d)
        cases.append((signs, failing))
    return cases


def odd_flow(n, edges, signs):
    # Recover an actual modular edge assignment from an integral transshipment.
    graph = [[] for _ in range(n + 2)]
    source, sink = n, n + 1

    def add(u, v, cap):
        graph[u].append([v, cap, len(graph[v])])
        graph[v].append([u, 0, len(graph[u]) - 1])

    demand = [5 * s for s in signs]
    refs = []
    for u, v in edges:
        refs.append((u, len(graph[u])))
        add(u, v, 3)
        demand[u] += 3
        demand[v] -= 3
    assert sum(demand) == 0 and all(x % 2 == 0 for x in demand)
    required = 0
    for v, amount in enumerate(demand):
        if amount > 0:
            add(source, v, amount // 2)
            required += amount // 2
        elif amount < 0:
            add(v, sink, -amount // 2)
    while required:
        seen = {source: None}
        queue = deque([source])
        while queue and sink not in seen:
            u = queue.popleft()
            for i, (v, cap, _) in enumerate(graph[u]):
                if cap and v not in seen:
                    seen[v] = (u, i)
                    queue.append(v)
        if sink not in seen:
            return None
        path = []
        v = sink
        while v != source:
            u, i = seen[v]
            path.append((u, i))
            v = u
        amount = min(graph[u][i][1] for u, i in path)
        for u, i in path:
            v, _, back = graph[u][i]
            graph[u][i][1] -= amount
            graph[v][back][1] += amount
        required -= amount
    row = [2 * (3 - graph[u][i][1]) - 3 for u, i in refs]
    divergence = [0] * n
    for (u, v), x in zip(edges, row):
        assert x in (-3, -1, 1, 3)
        divergence[u] += x
        divergence[v] -= x
    assert divergence == [5 * s for s in signs]
    return [x % 5 for x in row]


def accepted(word, order):
    total = 0
    for j, i in enumerate(order, start=1):
        total += word[i]
        if 2 <= j <= len(word) - 2 and total % 5 == 0:
            return False
    return total % 5 == 0 and all(word)


def any_tree_row(second):
    k = len(second)
    for middle in product(range(1, 5), repeat=k - 2):
        word = (1,) + middle + ((-1 - sum(middle)) % 5,)
        if accepted(word, range(k)) and accepted(word, second):
            return True
    return False


def tree_support_audit():
    trees = [[(0, -1), (1, -1), (2, -1)]]
    counts = []
    for k in range(3, 8):
        words = [word for middle in product(range(1, 5), repeat=k - 2)
                 if (word := (1,) + middle + ((-1 - sum(middle)) % 5,))[-1]]
        full = (1 << len(words)) - 1
        split_ok = {}
        for mask in range(1, 1 << k):
            places = [i for i in range(k) if mask >> i & 1]
            split_ok[mask] = sum(1 << j for j, word in enumerate(words)
                                 if sum(word[i] for i in places) % 5)
        supports = set()
        next_trees = []
        for edges in trees:
            neighbors = {}
            for u, v in edges:
                neighbors.setdefault(u, []).append(v)
                neighbors.setdefault(v, []).append(u)
            support = full

            def descend(v, parent):
                nonlocal support
                if v >= 0:
                    return 1 << v
                bank = sum(descend(w, v) for w in neighbors[v] if w != parent)
                if parent is not None:
                    support &= split_ok[bank]
                return bank

            descend(-1, None)
            for i in range(k):
                for j in range(i):
                    no_opposites = not (support & ~split_ok[(1 << i) | (1 << j)])
                    assert no_opposites == (neighbors[i][0] == neighbors[j][0])
            supports.add(support)
            if k < 7:
                new = 1 - k
                for i, (u, v) in enumerate(edges):
                    next_trees.append(edges[:i] + edges[i + 1:]
                                      + [(u, new), (v, new), (k, new)])
        assert len(supports) == len(trees)
        counts.append(len(trees))
        trees = next_trees
    return counts


def main():
    assert (tree_counts := tree_support_audit()) == [1, 3, 15, 105, 945]
    print("Distinct physical tree supports at arities 3 through 7:", tree_counts)
    complete = [(i, j) for i in range(4) for j in range(i + 1, 4)]
    cube = [(v, v ^ (1 << j)) for v in range(8) for j in range(3)
            if not (v >> j & 1)]
    rot = audit_rotations(4, complete) + audit_rotations(8, cube)
    assert all(rot[key] > 0 for key in ("rotation", "merge", "odd close",
                                         "even close", "land at singleton"))

    rng = Random(362)
    cases = []
    for k in range(4, 9):
        for _ in range(3):
            order = list(range(k))
            rng.shuffle(order)
            cases.append(order)
    # A six-edge obstruction to these path phases, with a live full row.
    # Left path endpoints (labels 0,1 and 7,8) own four contacts of a
    # cyclic shore. On the right path it occupies sites 1,3,4,5.
    cases.append([2, 3, 0, 4, 7, 1, 8, 5, 6])
    checked = sixes = 0
    for order in cases:
        k = len(order)
        m = k - 2
        edges = caterpillars(order)
        assert any_tree_row(order)
        for signs, failing in cut_audit(k, order):
            row = odd_flow(2 * m, edges, signs)
            assert (row is None) == bool(failing)
            if row:
                wire = row[-k:]
                assert accepted(wire, range(k)) and accepted(wire, order)
            sixes += failing.count(6)
            checked += 1
    assert 6 in cut_audit(9, cases[-1])[0][1]
    long_order = list(range(257))
    rng.shuffle(long_order)
    m = len(long_order) - 2
    row = odd_flow(2 * m, caterpillars(long_order), star_signs(m, (1, -1)))
    assert row and accepted(row[-257:], range(257)) and accepted(row[-257:], long_order)
    print("Rotation checks:", dict(sorted(rot.items())))
    print(f"{checked} bisections compared with every cut and integral transshipment;"
          f" {sixes} failing width-six shores. Direct tree rows for all {len(cases)} cases.")
    print("Independent 257-contact contraction: both trees accept the returned wire currents.")


if __name__ == "__main__":
    main()
